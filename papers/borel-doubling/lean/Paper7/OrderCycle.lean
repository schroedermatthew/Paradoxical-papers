import Mathlib.Logic.Equiv.Fin.Rotate
import Paper7.OrderRows
import Paper7.Lists

/-!
# Paper 7, §9.3. Closing the cycles

Read the even positions in increasing order followed by the odd positions in
decreasing order. This is a permutation of all positions. Every cyclic gap
is at most two, including the closing gap. Rotation in this new order has
exact period k at every point.
-/

noncomputable section
open Function Classical Fin.NatCast
open scoped Fin.CommRing
namespace Paper7.Ordering

variable {X : Type*} [MeasurableSpace X] {k : ℕ} {R : X → X → Prop}

/-- Put all even positions first and all odd positions last. -/
def zigzag (i : Fin k) : Fin k :=
  if h : 2*i.val < k then ⟨2*i.val,h⟩ else ⟨2*(k-i.val)-1,by omega⟩

theorem zigzag_injective : Injective (zigzag (k := k)) := by
  intro i j e
  have := congrArg Fin.val e
  unfold zigzag at this
  apply Fin.ext
  split_ifs at this <;> simp only at this <;> omega

def zig (k : ℕ) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective zigzag zigzag_injective.bijective_of_finite

theorem zig_gap (hk : 2 ≤ k) (i : Fin k) :
    (zig k i).val ≤ (zig k (finRotate k i)).val + 2 ∧
      (zig k (finRotate k i)).val ≤ (zig k i).val + 2 := by
  let _ : NeZero k := ⟨by omega⟩
  have hone : (1 : Fin k).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt hk]
  change (zigzag i).val ≤ (zigzag (finRotate k i)).val + 2 ∧
    (zigzag (finRotate k i)).val ≤ (zigzag i).val + 2
  rw [finRotate_apply]
  unfold zigzag
  simp only [Fin.val_add_eq_ite,hone]
  split_ifs <;> simp only <;> omega

namespace Rows

variable (L : Rows X k)

theorem lookup (p : Fin k → Fin k) :
    Measurable (fun x => L.row x (p (L.pos x))) :=
  measurable_switch (L.index.comp p) (fun i x => L.row x i) L.entry

/-- A permutation of positions acts Borelly within each row. -/
def permute (p : Equiv.Perm (Fin k)) : X ≃ᵐ X where
  toFun x := L.row x (p (L.pos x))
  invFun x := L.row x (p.symm (L.pos x))
  left_inv x := by simp only [L.same,L.position,Equiv.symm_apply_apply,L.self]
  right_inv x := by simp only [L.same,L.position,Equiv.apply_symm_apply,L.self]
  measurable_toFun := L.lookup p
  measurable_invFun := L.lookup p.symm

def rotate : X ≃ᵐ X := L.permute (((zig k).symm.trans (finRotate k)).trans (zig k))

theorem rotate_eq (x) :
    L.rotate x = L.row x (zig k (finRotate k ((zig k).symm (L.pos x)))) := rfl

theorem rotate_iterate [NeZero k] (x : X) (n : ℕ) :
    (⇑L.rotate)^[n] x = L.row x (zig k ((zig k).symm (L.pos x) + (n : Fin k))) := by
  induction n with
  | zero => simp [L.self]
  | succ n ih =>
    rw [iterate_succ_apply',ih,L.rotate_eq,L.same,L.position,Equiv.symm_apply_apply,
      finRotate_apply,Nat.cast_succ,add_assoc]

/-- This proves the exact period, including when k is composite. -/
theorem rotate_period (hk : 2 ≤ k) (x : X) : minimalPeriod (⇑L.rotate) x = k := by
  let _ : NeZero k := ⟨by omega⟩
  apply Nat.dvd_antisymm
  · rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    change (⇑L.rotate)^[k] x = x
    rw [L.rotate_iterate, Fin.natCast_self,add_zero,
      Equiv.apply_symm_apply,L.self]
  · let n := minimalPeriod (⇑L.rotate) x
    have e : (⇑L.rotate)^[n] x = x := isPeriodicPt_minimalPeriod _ _
    rw [L.rotate_iterate] at e
    have he := L.injective x (e.trans (L.self x).symm)
    have h := congrArg (zig k).symm he
    rw [Equiv.symm_apply_apply] at h
    exact Fin.natCast_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))

end Rows

namespace Short

variable {L : Rows X k}

theorem gap (h : Short R L) (x : X) (i j : Fin k)
    (ha : i.val ≤ j.val + 2) (hb : j.val ≤ i.val + 2) :
    Steps R 10 (L.row x i) (L.row x j) := by
  rcases (show i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      i.val + 2 = j.val ∨ j.val + 2 = i.val by omega) with h' | h' | h' | h' | h'
  · subst j
    exact (Steps.stay _).weaken (by decide)
  · exact (h.one x i j h').weaken (by decide)
  · exact (h.one x j i h').rev.weaken (by decide)
  · exact h.two x i j h'
  · exact (h.two x j i h').rev

theorem rotate_bound (h : Short R L) (hk : 2 ≤ k) (x : X) :
    Steps R 10 x (L.rotate x) := by
  let i := (zig k).symm (L.pos x)
  obtain ⟨ha,hb⟩ := zig_gap hk i
  have e := h.gap x _ _ ha hb
  rw [L.rotate_eq]
  simpa only [i,Equiv.apply_symm_apply,L.self] using e

theorem cycles (h : Short R L) (hk : 2 ≤ k) :
    ∃ σ : X ≃ᵐ X, (∀ x, minimalPeriod (⇑σ) x = k) ∧ ∀ x, Steps R 10 x (σ x) :=
  ⟨L.rotate,L.rotate_period hk,h.rotate_bound hk⟩

/-- The directed lists also give the successor representation used in §10. -/
def advance (i : Fin k) : Fin k := if h : i.val + 1 < k then ⟨i.val + 1,h⟩ else i

theorem advance_val (i : Fin k) (h : i.val + 1 < k) :
    (advance i).val = i.val + 1 := by simp [advance,h]

def block {L : Rows X (k+2)} (h : Short R L) : Lists.Block (Steps R 6) k where
  next x := L.row x (advance (L.pos x))
  pos x := (L.pos x).val
  borel := L.lookup advance
  measurable_pos := by
    apply measurable_to_countable'
    intro n
    exact L.index.comp Fin.val n
  small x := (L.pos x).isLt
  step x hx := by
    have e := h.one x _ _ (advance_val _ hx).symm
    rwa [L.self] at e
  rise x hx := by rw [L.position,advance_val _ hx]
  inj x y hx hy he := by
    have hpos := congrArg L.pos he
    rw [L.position,L.position] at hpos
    have hp := congrArg Fin.val hpos
    rw [advance_val _ hx,advance_val _ hy] at hp
    have ep : L.pos x = L.pos y := Fin.ext (Nat.succ.inj hp)
    have er := L.disjoint_or_equal he
    exact (L.self x).symm.trans (by rw [er,ep,L.self])
  prev x hx := by
    let j : Fin (k+2) := ⟨(L.pos x).val - 1,by omega⟩
    have hn : j.val + 1 = (L.pos x).val := by simp only [j]; omega
    have hl : j.val + 1 < k+2 := by omega
    have hj : advance j = L.pos x := Fin.ext ((advance_val j hl).trans hn)
    refine ⟨L.row x j,?_,?_⟩
    · rwa [L.position]
    · rw [L.same,L.position,hj,L.self]

end Short
end Paper7.Ordering
