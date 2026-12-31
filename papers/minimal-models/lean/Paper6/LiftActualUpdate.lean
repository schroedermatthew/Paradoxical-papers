import Paper6.LiftActualInput
import Paper6.LiftActualRules

/-! # Borel completion of both copies on the board (§7.1)

The assignment on fixed generators is unchanged. Complete the arrow
coordinates independently for each layer and copy, using one bit per
variable list. The canonical Borel choice sets these bits to zero. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow Paper6.Board

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {k m n ℓ h q : ℕ} {d : Basis Γ m} {A : Graph Γ X n ℓ}
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}

namespace PreRow
variable [NeZero k] (u : PreRow A d k q)
  (count : u.Counts D hs ha h) (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
  [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul Γ X]

structure BorelInput : Prop where
  protect : MeasurableSet u.P
  fixed : ∀ i j, Measurable (u.f i j)
  arrow : ∀ i t, Measurable (u.a i t)

theorem div_measurable (mbl : u.BorelInput) (i : Fin k) : Measurable (u.div i) := by
  have f : Measurable (u.fixedDiv i) :=
    (measurable_of_countable fun a : Index m → ℤ => ∑ j, a j).comp
      (Measurable.of_eval (f := fun x j => u.f i j x - u.f (prev k i) j (d.pos j • x))
        fun j => (mbl.fixed _ _).sub ((mbl.fixed _ _).comp
          (continuous_const_smul (d.pos j)).measurable))
  have out : Measurable fun x => ∑ t, u.a i t x :=
    (measurable_of_countable fun a : Fin n → ℤ => ∑ t, a t).comp
      (Measurable.of_eval (mbl.arrow i))
  have inc : Measurable A.incoming := by
    refine measurable_finset_iff.mpr fun e => ?_
    simp only [Graph.incoming,mem_filter,mem_univ,true_and]
    exact (measurableSet_setOfPred.mp ((A.lc e.1).isClopen_fiber e.2.val).isOpen.measurableSet).comp
      (continuous_const_smul e.2.val⁻¹).measurable
  have into : Measurable fun x => ∑ e ∈ A.incoming x, u.a i e.1 (A.source e x) :=
    (measurable_of_countable fun a : Finset A.Candidate × (A.Candidate → ℤ) =>
      ∑ e ∈ a.1, a.2 e).comp (inc.prodMk
        (Measurable.of_eval fun e => (mbl.arrow i e.1).comp (continuous_const_smul e.2.val⁻¹).measurable))
  exact f.add (out.sub into)

/-- (18) in every layer of a Case II copy, including Borel regularity. -/
theorem layer_completion (mbl : u.BorelInput) (i : Fin k) :
    ∃ a : X → Γ → Fin n → ℤ, Measurable a ∧
      (∀ x g v t, a (g • x) (g*v) t = a x v t) ∧
      (∀ x, (u.prescription count big i).Solves x (a x)) ∧
      ∀ x v (hx : v⁻¹ • x ∉ u.P),
        a x v ((A.available u.P (v⁻¹ • x)).min' ((u.outside count big i).nonempty _ hx)) = 0 :=
  (u.prescription count big i).equation18 mbl.protect
    (measurable_const.sub (u.div_measurable mbl i)) (Measurable.of_eval (mbl.arrow i))

end PreRow
end Paper6.Lift
