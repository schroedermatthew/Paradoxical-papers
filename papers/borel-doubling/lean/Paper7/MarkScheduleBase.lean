import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.Nat.Pairing
import Paper7.MarkBoard
import Paper7.LayerShiftBase

/-! # Paper 7, §14.4. A clock and routing rule on reduced words

A bit is indexed by a reduced word, a component and a digit. Give the
empty word a terminal code for its component and digit. Prepending any
letter uses the successor of the previous code as the second entry of
a pairing function. The new code is strictly larger, even with infinitely
many possible letters. -/

noncomputable section
open Function Monoid Monoid.CoprodI Classical
open Paper7.Layer (place place_inj)

namespace Paper7.MarksGame

abbrev Words (I H : Type) [Group H] := Word (fun _ : I => H)
abbrev Bit (I H : Type) [Group H] := Words I H × I × ℕ

variable {I H : Type} [Group H]

private abbrev Symbol (I H : Type) := Σ _ : I, H

section Clock

variable [Countable I] [Countable H]

private def tick : List (Symbol I H) → I × ℕ → ℕ
  | [],p => Nat.pair (place _ p) 0
  | a :: w,p => Nat.pair (place _ a) (tick w p + 1)

omit [Group H] in
private theorem tick_unique (w v : List (Symbol I H)) (p q : I × ℕ)
    (e : tick w p = tick v q) : w = v ∧ p = q := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,place_inj _ (Nat.pair_eq_pair.mp e).1⟩
    | cons => simp [tick,Nat.pair_eq_pair] at e
  | cons a w ih =>
    cases v with
    | nil => simp [tick,Nat.pair_eq_pair] at e
    | cons b v =>
      rw [tick,tick,Nat.pair_eq_pair] at e
      obtain ⟨rfl,rfl⟩ := ih v (Nat.succ.inj e.2)
      rw [place_inj _ e.1]
      exact ⟨rfl,rfl⟩

def schedule (I H : Type) [Group H] [Countable I] [Countable H] :
    Schedule (Bit I H) I where
  time d := tick d.1.toList d.2
  unique := by
    rintro ⟨w,p⟩ ⟨v,q⟩ e
    obtain ⟨h,k⟩ := tick_unique w.toList v.toList p q e
    exact Prod.ext (Word.ext h) k
  owner d := d.1.fstIdx.getD d.2.1

end Clock

/-- Factor `i` may strip a leading letter in its own group. The
resulting tail determines whether to use the input or a reply. -/
def route (i : I) (d : Bit I H) : H × (ℕ ⊕ Bit I H) :=
  let p := Word.equivPair i d.1
  (p.head,if p.tail = Word.empty ∧ d.2.1 = i then .inl d.2.2 else .inr (p.tail,d.2))

theorem route_key (i : I) (k : ℕ) :
    route i (Word.empty,i,k) = ((1 : H),Sum.inl k) := by
  have a : (Word.empty : Words I H).fstIdx ≠ some i := by simp [Word.fstIdx]
  simp only [route,Word.equivPair_eq_of_fstIdx_ne a,eq_self,true_and,ite_true]

variable [Countable I] [Countable H]

theorem route_outside (i : I) (d : Bit I H) (hd : (schedule I H).owner d ≠ i) :
    route i d = (1,Sum.inr d) := by
  obtain ⟨w,j,k⟩ := d
  change w.fstIdx.getD j ≠ i at hd
  have a : w.fstIdx ≠ some i := by
    intro e
    exact hd (by rw [e]; rfl)
  have b : ¬ (w = Word.empty ∧ j = i) := by
    rintro ⟨rfl,rfl⟩
    exact hd rfl
  simp only [route,Word.equivPair_eq_of_fstIdx_ne a,ite_eq_right b]

theorem route_earlier (i : I) (d : Bit I H) (hd : (schedule I H).owner d = i)
    (h : H) (e : Bit I H) (he : route i d = (h,Sum.inr e)) :
    (schedule I H).time e < (schedule I H).time d := by
  obtain ⟨w,j,k⟩ := d
  change w.fstIdx.getD j = i at hd
  induction w using Word.consRecOn with
  | empty =>
    change j = i at hd
    subst j
    rw [route_key] at he
    simp at he
  | cons l a w hn ha _ =>
    rw [Word.fstIdx_cons] at hd
    change l = i at hd
    subst l
    have pair : Word.equivPair i (Word.cons a w hn ha) = ⟨a,w,hn⟩ := by
      apply (Word.equivPair i).eq_symm_apply.mp
      rw [Word.equivPair_symm,Word.rcons]
      simp [ha]
    simp only [route,pair] at he
    split at he
    · simp at he
    obtain rfl : (w,j,k) = e := Sum.inr.inj (congrArg Prod.snd he)
    exact Nat.right_le_pair (place _ (Sigma.mk i a : Symbol I H)) (tick w.toList (j,k) + 1)

/-- One game for each factor, with all the factor's translates of that
game running on the same clock. -/
def board (i : I) (H : Type) [Group H] [Countable H] : Board (schedule I H) i H where
  route := route i
  outside := route_outside i
  earlier := route_earlier i
  key k := (Word.empty,i,k)
  head := route_key i

abbrev includeFactor (i : I) : H →* CoprodI (fun _ : I => H) :=
  CoprodI.of (M := fun _ : I => H) (i := i)

theorem board_translate (i : I) (a : H) (w : Words I H) (p : I × ℕ) :
    (board i H).route (includeFactor i a • w,p) =
      (a*((board i H).route (w,p)).1,((board i H).route (w,p)).2) := by
  change route i (includeFactor i a • w,p) = (a*(route i (w,p)).1,(route i (w,p)).2)
  simp only [route,includeFactor,Word.equivPair_smul_same]

end Paper7.MarksGame
