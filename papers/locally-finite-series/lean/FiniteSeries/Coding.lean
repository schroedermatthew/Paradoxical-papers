import FiniteSeries.Words
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # §6.3. From an eventual-equality coding of the shift to Borel hyperfiniteness -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Coding

abbrev Config (G : Type) := G → ℕ → Bool

def shift (g : G) (x : Config G) : Config G := fun a => x (g⁻¹*a)

theorem exhaustion (f : X → ℕ → Bool) (m : Measurable f) (i : Function.Injective f)
    (e : ∀ x y, y ∈ MulAction.orbit G x ↔ ∃ n : ℕ, ∀ k ≥ n, f x k = f y k) :
    Hyperfinite G X := by
  let R (n : ℕ) : Part X := {
    r := fun x y => ∀ k ≥ n, f x k = f y k
    iseqv := ⟨fun _ _ _ => rfl,fun h k l => (h k l).symm,
      fun h g k l => (h k l).trans (g k l)⟩
    test := Measurable.forall fun k => measurable_const.imp
      (((measurable_pi_apply k).comp (m.comp measurable_fst)).eq
        ((measurable_pi_apply k).comp (m.comp measurable_snd))) }
  refine ⟨R,?_,fun _ _ _ h k l => h k ((Nat.le_succ _).trans l),e⟩
  intro n x
  let u (y) (j : Fin n) := f y j
  refine Set.Finite.of_injOn (f := u) (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite Set.univ)
  intro y hy z hz eq
  apply i
  funext k
  by_cases h : k < n
  · exact congrFun eq ⟨k,h⟩
  exact (hy k (le_of_not_gt h)).symm.trans (hz k (le_of_not_gt h))

/-- Conditional only on the coding supplied by [Z] or [HR] for the
shift. No freeness assumption is needed in this implication. -/
theorem transfer [StandardBorelSpace X] [MeasurableConstSMul G X]
    (c : Config G → ℕ → Bool) (m : Measurable c) (i : Function.Injective c)
    (classification : ∀ u v, (∃ g, shift g u = v) ↔
      ∃ n : ℕ, ∀ k ≥ n, c u k = c v k) : Hyperfinite G X := by
  obtain ⟨b,mb,ib⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let f (x : X) (a : G) := b (a⁻¹ • x)
  have mf : Measurable f := Measurable.of_eval fun a => mb.comp (measurable_const_smul _)
  have inj : Function.Injective f := by
    intro x y eq
    have h := congrFun eq 1
    simp only [f,inv_one,one_smul] at h
    exact ib h
  have equiv (x) (g) : f (g • x) = shift g (f x) := by
    funext a
    simp [f,shift,mul_smul]
  apply exhaustion _ (m.comp mf) (i.comp inj)
  intro x y
  simp only [Function.comp_apply]
  rw [← classification (f x) (f y)]
  exact ⟨fun ⟨g,e⟩ => ⟨g,(equiv x g).symm.trans (congrArg f e)⟩,
    fun ⟨g,e⟩ => ⟨g,inj ((equiv x g).trans e)⟩⟩

#print axioms transfer

end Coding
end FiniteSeries
