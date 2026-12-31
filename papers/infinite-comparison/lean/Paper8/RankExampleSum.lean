import Paper8.RankExampleClass
import Paper8.RankHyper
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Countable

/-! §7.4. The restricted direct product of the free nilpotent groups
on two generators of successive classes. The class-zero term is trivial.
Each element lies at a finite stage of the upper central series. -/

open Finset
open scoped Classical commutatorElement
noncomputable section
namespace Paper8.Jordan

def directSum : Subgroup (∀ c : ℕ, Factor c) where
  carrier := {f | {c | f c ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    apply (hx.union hy).subset
    intro c hc
    change x c * y c ≠ 1 at hc
    by_contra h
    have hx' : x c = 1 := by_contra (fun e => h (Or.inl e))
    have hy' : y c = 1 := by_contra (fun e => h (Or.inr e))
    exact hc (by rw [hx',hy',one_mul])
  inv_mem' {x} hx := by
    apply hx.subset
    intro c hc h
    exact hc (show (x c)⁻¹ = 1 by rw [h,inv_one])

abbrev Kernel := ↥directSum

def coordinate (c : ℕ) : Kernel →* Factor c := MonoidHom.mk' (fun x => x.val c) (fun _ _ => rfl)

def includeFactor (c : ℕ) : Factor c →* Kernel :=
  MonoidHom.mk' (fun x => ⟨Pi.mulSingle c x,by
    apply (Set.finite_singleton c).subset
    intro i hi
    by_contra h
    exact hi (Pi.mulSingle_eq_of_ne h x)⟩) fun x y => by
      apply Subtype.ext
      funext i
      change (Pi.mulSingle c (x*y) : ∀ i : ℕ, Factor i) i = Pi.mulSingle c x i * Pi.mulSingle c y i
      by_cases h : i = c
      · subst i; simp
      · simp [Pi.mulSingle_eq_of_ne h]

theorem include_inj (c : ℕ) : Function.Injective (includeFactor c) := by
  have left : Function.LeftInverse (coordinate c) (includeFactor c) := fun x => Pi.mulSingle_eq_same _ _
  exact left.injective

theorem element_stage (x : Kernel) (n : ℕ)
    (h : ∀ i, x.val i ∈ Subgroup.upperCentralSeries (Factor i) n) :
    x ∈ Subgroup.upperCentralSeries Kernel n := by
  induction n generalizing x with
  | zero =>
    apply Subgroup.mem_bot.mpr
    exact Subtype.ext (funext fun i => Subgroup.mem_bot.mp (h i))
  | succ n ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    intro i
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp (h i) (y.val i)

theorem finite_stage (x : Kernel) : ∃ n : ℕ, x ∈ Subgroup.upperCentralSeries Kernel n := by
  have hf : {i | x.val i ≠ 1}.Finite := x.property
  let n := hf.toFinset.sup id
  refine ⟨n,element_stage x n (fun i => ?_)⟩
  by_cases hi : x.val i = 1
  · rw [hi]
    exact Subgroup.one_mem _
  have le : i ≤ n := le_sup (f := id) (hf.mem_toFinset.mpr hi)
  apply Subgroup.upperCentralSeries_mono _ le
  rw [central_factor]
  exact Subgroup.mem_top _

theorem hypercentral : Hypercentral Kernel := by
  intro M _ hM
  by_contra hn
  have le (n : ℕ) : Subgroup.upperCentralSeries Kernel n ≤ M := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      intro x hx
      exact by_contra fun e => hn ⟨x,e,fun y => ih (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y)⟩
  apply hM.not_ge
  intro x _
  obtain ⟨n,hx⟩ := finite_stage x
  exact le n hx

end Paper8.Jordan
