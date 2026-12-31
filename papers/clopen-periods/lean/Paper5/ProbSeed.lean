import Mathlib.Topology.Separation.DisjointCover
import Paper5.ProbField

/-!
# Discrete names and finite alphabets for the amenability tests (§10)
-/

noncomputable section
namespace Paper5.Insert
open Set Topology TopologicalSpace AmenableModel
namespace Layer
variable {Γ A : Type} [Group Γ] [TopologicalSpace A] [CompactSpace A]
  [T2Space A] [ZeroDimensionalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]

theorem from_action (h : TopologicallyAmenable Γ A) (i : Index Γ) :
    ∃ L : Layer Γ, L.tests = i.1 ∧ L.δ = bound i ∧
      ∃ f : C(A,Values Γ), (∀ (g : Γ) x, f (g • x) = g • f x) ∧
        ∀ r > 0, ∀ x, L.Good r (f x) := by
  let d := bound i
  have hd : 0 < d := by unfold d bound; positivity
  have hε : 0 < d/4 := by positivity
  obtain ⟨p,hp,eq⟩ := h i.1 (d/4) hε
  let V := {x : LOne Γ // x.IsProb}
  let f : C(A,V) := ⟨fun x => ⟨p x,hp x⟩,p.continuous.subtype_mk _⟩
  let S := {z : V × V | ‖z.1.val - z.2.val‖ < d/4}
  have hs : S ∈ nhdsSet (diagonal V) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨x,y⟩ (rfl : x = y)
    have ho : IsOpen S := isOpen_lt (Continuous.norm (Continuous.sub
      (continuous_subtypeVal.comp continuous_fst) (continuous_subtypeVal.comp continuous_snd))) continuous_const
    exact ho.mem_nhds (by simpa [S])
  obtain ⟨n,g,v,hg,hv⟩ := f.exists_finite_approximation_of_mem_nhds_diagonal hs
  let a : C(A,DiscreteValue Γ) := ⟨fun x => ⟨(v (g x)).val⟩,
    (continuous_of_discreteTopology (f := fun k => DiscreteValue.mk (v k).val)).comp hg⟩
  let W := range fun j => (v j).val
  have hc : IsCompact W := (finite_range _).isCompact
  have incl : W ⊆ {x : LOne Γ | x.IsProb} := by
    rintro _ ⟨j,rfl⟩
    exact (v j).property
  let L : Layer Γ := ⟨i.1,d,hd,closure (convexHull ℝ W),
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨hc.totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩,
    (convex_convexHull ℝ _).closure, fun _ hx =>
      closure_minimal (convexHull_min incl LOne.convex_prob) LOne.closed_prob hx⟩
  refine ⟨L,rfl,rfl,Field.code Γ a, Field.code_eq a,fun r hr x =>
    ⟨fun t => subset_closure (subset_convexHull ℝ W ⟨g (t⁻¹ • x),rfl⟩),
      d,show d < (1+r)*d by nlinarith,fun t s hs => ?_⟩⟩
  have near (x : A) : ‖p x - (a x).val‖ ≤ d/4 :=
    (show ‖p x - (a x).val‖ < d/4 from hv x).le
  change ‖(a ((t*s⁻¹)⁻¹ • x)).val - LOne.move s (a (t⁻¹ • x)).val‖ ≤ d
  rw [mul_inv_rev, inv_inv, mul_smul]
  exact (rounded_error (near _) (near _) (eq _ hs _).le).trans (by linarith)


/-- Finite rounding is continuous on the discrete value set. -/
theorem net (L : Layer Γ) (hne : L.K.Nonempty) :
    ∃ (n : ℕ) (v : Fin n → LOne Γ) (f : C(DiscreteValue Γ,Fin n)),
      (∀ i, (v i).IsProb) ∧ ∀ p : DiscreteValue Γ, p.val ∈ L.K → ‖p.val - v (f p)‖ ≤ L.δ := by
  classical
  let _ : CompactSpace L.K := isCompact_iff_compactSpace.mp L.compact
  let _ : Nonempty L.K := hne.to_subtype
  let U : L.K → Set (LOne Γ) := fun x => {y | ‖y - x.val‖ < L.δ}
  obtain ⟨T,hT⟩ := L.compact.elim_finite_subcover U
    (fun x => isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,by simpa [U] using L.pos⟩)
  let e := Fintype.equivFin ↥T
  let v := fun i => (e.symm i).val.val
  have approx (y : L.K) : ∃ i, ‖y.val - v i‖ ≤ L.δ := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hT y.property)
    obtain ⟨h,hx⟩ := mem_iUnion.mp hx
    refine ⟨e ⟨x,h⟩,?_⟩
    simpa [v] using (show ‖y.val - x.val‖ < L.δ from hx).le
  choose j hj using approx
  let f : DiscreteValue Γ → Fin (Fintype.card ↥T) :=
    fun p => if h : p.val ∈ L.K then j ⟨p.val,h⟩ else j (Classical.choice inferInstance)
  refine ⟨_,v,⟨f,continuous_of_discreteTopology⟩,fun i => L.prob _ (e.symm i).val.property,?_⟩
  intro p hp
  change ‖p.val - v (f p)‖ ≤ _
  simpa [f,hp] using hj ⟨p.val,hp⟩

end Layer
end Paper5.Insert
