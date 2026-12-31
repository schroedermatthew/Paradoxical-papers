import Paper7.RecurrentDirection
import Paper2.Bits

/-! # Paper 7 §6.3. A bit separating every entering periodic ray

A stronger simplification is available for the direction just built.
The whole ray uses only finitely many signed slots, since the initial
segment before the period is finite as well. Pick a bit level above
every one of those slots and the distinguished edge. Only depth on
that single low-level component is needed. The square indicator of
Paper 2 serves in place of the powers-of-two indicator.
-/

noncomputable section
open Set Function Classical Paper2.EdgeGame
namespace Paper7.Recurrent

def Away (a : Slot) (v : Γ) := v.toWord.head? ≠ some a

def Guard (n : ℕ) (a : Slot) (z : Raw) :=
  ∀ (v : Γ) (j : ℕ), Away a v → level n a ≤ j →
    (∀ b ∈ v.toWord, level n b ≤ j) → (z (v,j)).bit = squares v.toWord.length

namespace Direction
variable {n : ℕ}

structure Compass (n : ℕ) where
  a : Z n → Slot
  meas : Measurable a
  law : ∀ x ∉ freePart n, a (go a x) ≠ rev (a x) ∧
    ∃ i p : ℕ, 0 < p ∧ (go a)^[i+p] x = (go a)^[i] x

theorem exists_compass (n : ℕ) : Nonempty (Compass n) := by
  obtain ⟨a,h,m⟩ := exists_direction n
  exact ⟨a,h,m⟩

namespace Compass
variable (D : Compass n) {x : Z n}

def walk (x : Z n) : ℕ → Γ
  | 0 => 1
  | k+1 => walk x k * edge (D.a ((go D.a)^[k] x))

theorem read_walk (x : Z n) (k : ℕ) :
    (go D.a)^[k] x = (D.walk x k)⁻¹ • x := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,mul_inv_rev,mul_smul,iterate_succ_apply',ih]
    rfl

theorem outside (hx : x ∉ freePart n) (k : ℕ) : (go D.a)^[k] x ∉ freePart n := by
  rw [D.read_walk]
  exact off hx _

theorem append (hx : x ∉ freePart n) (k : ℕ) :
    (D.walk x (k+1)).toWord = (D.walk x k).toWord ++ [D.a ((go D.a)^[k] x)] := by
  induction k with
  | zero => simp [walk,edge,FreeGroup.toWord_mk,FreeGroup.IsReduced.singleton.reduce_eq]
  | succ k ih =>
    rw [walk,reduced_step,ite_eq_right]
    rw [ih,iterate_succ_apply']
    simp only [List.getLast?_append,List.getLast?_singleton]
    intro eq
    exact (D.law _ (D.outside hx k)).1
      ((congrArg rev (Option.some.inj eq)).trans (rev_invol _)).symm

theorem depth (hx : x ∉ freePart n) (k : ℕ) : (D.walk x k).toWord.length = k := by
  induction k with
  | zero => simp [walk]
  | succ k ih => simp [D.append hx,ih]

theorem periodic (hx : x ∉ freePart n) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k ≥ i, (go D.a)^[k+p] x = (go D.a)^[k] x := by
  obtain ⟨i,p,hp,h⟩ := (D.law x hx).2
  refine ⟨i,p,hp,?_⟩
  intro k le
  induction k,le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [show k+1+p = (k+p)+1 by omega,iterate_succ_apply',ih,iterate_succ_apply']

theorem bounded (hx : x ∉ freePart n) :
    ∃ j, ∀ k : ℕ, level n (D.a ((go D.a)^[k] x)) ≤ j := by
  obtain ⟨i,p,hp,h⟩ := D.periodic hx
  let f := fun k => level n (D.a ((go D.a)^[k] x))
  refine ⟨(Finset.range (i+p)).sup f,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases low : k < i+p
    · exact Finset.le_sup (f := f) (Finset.mem_range.mpr low)
    · have e := h (k-p) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [e]
      exact ih _ (by omega)

theorem avoids {a : Slot} (hx : x ∉ freePart n) (ne : D.a x ≠ a) (k : ℕ) :
    Away a (D.walk x k) := by
  induction k with
  | zero => simp [Away,walk]
  | succ k ih =>
    unfold Away at *
    rw [D.append hx]
    cases k with
    | zero => simp [walk,ne]
    | succ k =>
      rw [List.head?_append_of_ne_nil]
      · exact ih
      · exact fun e => by have := D.depth hx (k+1);rw [e] at this;simp at this

/-- The opposite endpoint cannot point into a guarded half. -/
theorem no_entry {a : Slot} (hx : x ∉ freePart n) (guard : Guard n a x.val) :
    D.a (step a • x) ≠ rev a := by
  intro incoming
  have ne : D.a x ≠ a := by
    have h := (D.law _ (off hx (step a))).1
    have e : go D.a (step a • x) = x := by
      rw [go,incoming,undo]
    rwa [e,incoming,rev_invol a] at h
  obtain ⟨i,hi⟩ := D.bounded hx
  let j := max i (level n a)
  have bound (k) : ∀ b ∈ (D.walk x k).toWord, level n b ≤ j := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      rw [D.append hx]
      intro b hb
      rcases List.mem_append.mp hb with h|h
      · exact ih _ h
      · rw [List.mem_singleton.mp h]
        exact (hi k).trans (le_max_left _ _)
  have h := read_periodic (fun z : Z n => (z.val (1,j)).bit) (D.periodic hx)
  have eq : (fun k : ℕ => (((go D.a)^[k] x).val (1,j)).bit) = squares := by
    funext k
    rw [D.read_walk,shift,inv_inv,mul_one,
      guard _ j (D.avoids hx ne k) (le_max_right _ _) (bound k),D.depth hx]
  exact aperiodic (eq ▸ h)

end Compass
end Direction
end Paper7.Recurrent