/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import Weiss.Walk

/-! # Bounded cumulative functions from the exclusion of inexpensive walks

The score of a walk with k rewards and d tokens is (A+1)k - d.
Dividing its maximum by A gives the continuous recurrence its unit increment.
Only the values at integer slots are needed here.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

variable {G X : Type*} [Group G] [MulAction G X]

namespace Walk
variable {S : Finset G} {hit : X → ℕ → Prop} {s d k A K Q : ℕ} {x y : X}

def attainable (S : Finset G) (hit : X → ℕ → Prop) (A K : ℕ)
    (x : X) (s v : ℕ) : Prop :=
  ∃ k ≤ K, ∃ d, walk S hit d x s k ∧ v + d ≤ k * (A+1)

def height (S : Finset G) (hit : X → ℕ → Prop) (A K : ℕ) (x : X) (s : ℕ) : ℕ :=
  Nat.findGreatest (attainable S hit A K x s) (K*A)

theorem height_spec :
    attainable S hit A K x s (height S hit A K x s) :=
  Nat.findGreatest_spec (Nat.zero_le _)
    ⟨0,Nat.zero_le _,0,by simp [walk],by simp⟩

theorem height_le : height S hit A K x s ≤ K * A :=
  Nat.findGreatest_le _

theorem att_le {v : ℕ} (hv : attainable S hit A K x s v) :
    v ≤ height S hit A K x s := by
  apply Nat.le_findGreatest _ hv
  obtain ⟨j,hj,d,hw,hh⟩ := hv
  have hf := fuel hw
  have := Nat.mul_le_mul_right A hj
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

theorem height_zero : height S hit A K x 0 = 0 := by
  obtain ⟨k,_,d,hw,hh⟩ := height_spec (S:=S) (hit:=hit) (A:=A) (K:=K) (x:=x) (s:=0)
  have := noSlot hw
  subst k
  rw [Nat.zero_mul] at hh
  omega

theorem height_mono {t : ℕ} (h : s ≤ t) :
    height S hit A K x s ≤ height S hit A K x t := by
  obtain ⟨k,hk,d,hw,hh⟩ := height_spec (S:=S) (hit:=hit) (A:=A) (K:=K) (x:=x) (s:=s)
  exact att_le ⟨k,hk,d,later hw h,hh⟩

theorem height_incr : height S hit A K x (s+1) ≤ height S hit A K x s + A := by
  obtain ⟨k,hk,d,hw,hh⟩ := height_spec (S:=S) (hit:=hit) (A:=A) (K:=K) (x:=x) (s:=s+1)
  rcases earlier hw with w | ⟨hk',hd,w⟩
  · exact (att_le ⟨k,hk,d,w,hh⟩).trans (Nat.le_add_right _ _)
  by_cases hb : height S hit A K x (s+1) ≤ A
  · omega
  have hc : height S hit A K x (s+1) - A ≤ height S hit A K x s := by
    refine att_le ⟨k-1, by omega, d-1, w, ?_⟩
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  omega

theorem height_adj (h : FOne.Adj S x y) :
    height S hit A K y s ≤ height S hit A K x s + 1 := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨k,hk,d,hw,hh⟩ := height_spec (S:=S) (hit:=hit) (A:=A) (K:=K) (x:=g • x) (s:=s)
  by_cases h : height S hit A K (g • x) s = 0
  · omega
  have hc : height S hit A K (g • x) s - 1 ≤ height S hit A K x s := by
    refine att_le ⟨k,hk,d+1,?_,by omega⟩
    rw [walk]; exact .inl ⟨g,hg,hw⟩
  omega

theorem height_hit (hs : 1 ∈ S) (no : ∀ x, ¬walk S hit (K*(A+1)) x Q K)
    (ht : s < Q) (h : hit x s) :
    height S hit A K x s + A ≤ height S hit A K x (s+1) := by
  obtain ⟨k,hk,d,hw,hh⟩ := height_spec (S:=S) (hit:=hit) (A:=A) (K:=K) (x:=x) (s:=s)
  have hlt : k < K := by
    rcases hk.lt_or_eq with h' | h'
    · exact h'
    · subst k
      exact False.elim (no x (lengthen hs (later hw ht.le) (by omega)))
  refine att_le ⟨k+1,hlt,d+1,?_,?_⟩
  · rw [walk]; exact .inr ⟨Nat.succ_pos _,s,Nat.lt_succ_self _,h,hw⟩
  · rw [Nat.add_mul,Nat.one_mul]; omega

theorem height_borel [Countable G] [MeasurableSpace X]
    (hm : ∀ g : G, Measurable (fun y : X => g • y))
    (ha : ∀ j, MeasurableSet {y | hit y j}) :
    Measurable (fun x => height S hit A K x s) := by
  have ge (v : ℕ) : MeasurableSet {y | v ≤ height S hit A K y s} := by
    have eq : {y | v ≤ height S hit A K y s} = {y | attainable S hit A K y s v} := by
      ext y
      refine ⟨fun hv => ?_, fun hy => att_le hy⟩
      obtain ⟨k,hk,d,hw,hh⟩ := height_spec (S:=S) (hit:=hit) (A:=A) (K:=K) (x:=y) (s:=s)
      exact ⟨k,hk,d,hw,(Nat.add_le_add_right hv d).trans hh⟩
    rw [eq]
    unfold attainable
    apply ex; intro k
    have e : {y | k ≤ K ∧ ∃ d, walk S hit d y s k ∧ v + d ≤ k * (A + 1)} =
        {_y | k ≤ K} ∩ {y | ∃ d, walk S hit d y s k ∧ v + d ≤ k * (A + 1)} :=
      Set.ext fun _ => Iff.rfl
    rw [e]
    apply MeasurableSet.inter (const _)
    apply ex; intro d
    have e' : {y | walk S hit d y s k ∧ v + d ≤ k * (A + 1)} =
        {y | walk S hit d y s k} ∩ {_y | v + d ≤ k * (A + 1)} := Set.ext fun _ => Iff.rfl
    rw [e']
    exact (bor_start hm ha d s k).inter (const _)
  apply measurable_to_nat; intro z
  let v := height S hit A K z s
  have eq : (fun x => height S hit A K x s) ⁻¹' {height S hit A K z s} =
      {y | v ≤ height S hit A K y s} \ {y | v+1 ≤ height S hit A K y s} := by
    ext y
    change height S hit A K y s = v ↔ v ≤ height S hit A K y s ∧ ¬ v+1 ≤ height S hit A K y s
    omega
  rw [eq]; exact (ge _).diff (ge _)


/-- A potential with the required increment and spatial bounds.
Slots for the predicate are indexed from zero. -/
theorem real_potential [Countable G] [MeasurableSpace X]
    (hm : ∀ g : G, Measurable (fun y : X => g • y))
    (hs : FOne.SymmMoves S) (ha : ∀ j, MeasurableSet {y | hit y j})
    (hA : 0 < A) (no : ∀ x, ¬walk S hit (K*(A+1)) x Q K) :
    ∃ F : X → ℕ → ℝ, (∀ s, Measurable (fun x => F x s)) ∧
      (∀ x, F x 0 = 0) ∧ (∀ x s, 0 ≤ F x s ∧ F x s ≤ (K : ℝ)) ∧
      (∀ x s, 0 ≤ F x (s+1) - F x s ∧ F x (s+1) - F x s ≤ 1) ∧
      (∀ x y, FOne.Adj S x y → ∀ s, |F x s - F y s| ≤ 1 / (A : ℝ)) ∧
      ∀ x s, s < Q → hit x s → 1 ≤ F x (s+1) - F x s := by
  let h := height S hit A K
  have hp : 0 < (A : ℝ) := by exact_mod_cast hA
  refine ⟨fun x s => (h x s : ℝ) / A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact (measurable_from_nat (f := fun a => (a : ℝ) / A)).comp
      (height_borel hm ha)
  · intro x; simp [h,height_zero]
  · intro x s
    refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
    exact_mod_cast (height_le : h x s ≤ K*A)
  · intro x s
    rw [← sub_div]
    have hm' : (h x s : ℝ) ≤ h x (s+1) := Nat.cast_le.mpr (height_mono (Nat.le_succ _))
    refine ⟨div_nonneg (sub_nonneg.mpr hm') hp.le,(div_le_iff₀ hp).mpr ?_⟩
    rw [one_mul,sub_le_iff_le_add']
    exact_mod_cast (height_incr : h x (s+1) ≤ h x s + A)
  · intro x y he s
    have he' : FOne.Adj S y x := by
      obtain ⟨g,hg,rfl⟩ := he
      exact ⟨g⁻¹,hs.2 _ hg,inv_smul_smul g x⟩
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
    apply abs_sub_le_iff.mpr
    constructor
    · rw [sub_le_iff_le_add']
      exact_mod_cast (height_adj he' : h x s ≤ h y s + 1)
    · rw [sub_le_iff_le_add']
      exact_mod_cast (height_adj he : h y s ≤ h x s + 1)
  · intro x s ht hh
    rw [← sub_div,le_div_iff₀ hp,one_mul,le_sub_iff_add_le']
    exact_mod_cast (height_hit hs.1 no ht hh : h x s + A ≤ h x (s+1))

end Walk
end Weiss
