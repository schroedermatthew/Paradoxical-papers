import Mathlib.Topology.Separation.Hausdorff
import Paper8.Labels

/-! §4.2. If finitely many group elements have distinct values at one
point, conjugates of this list separate the translates of neighborhoods
of finitely many compact pieces covering the space. -/

open Set
namespace Paper8
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

theorem separate_orbit {L : ℕ} (w : Fin L → G) {x : X}
    (hx : Function.Injective (fun i => w i • x)) :
    ∃ V : Set X, x ∈ V ∧ IsOpen V ∧
      ∀ i k, ∀ y ∈ V, ∀ z ∈ V, w i • y = w k • z → i = k := by
  let f (i : Fin L) := w i • x
  obtain ⟨W,hw,dis⟩ := (finite_range f).t2_separation
  let V := ⋂ i, (fun y : X => w i • y) ⁻¹' W (f i)
  refine ⟨V, mem_iInter.mpr (fun i => (hw (f i)).1),
    isOpen_iInter_of_finite (fun i => (hw _).2.preimage (continuous_const_smul _)), ?_⟩
  intro i k y hy z hz e
  apply hx
  by_contra hn
  have hd := dis (mem_range_self i) (mem_range_self k) hn
  have h₁ : w i • y ∈ W (f i) := mem_iInter.mp hy i
  have h₂ : w k • z ∈ W (f k) := mem_iInter.mp hz k
  rw [e] at h₁
  exact Set.disjoint_left.mp hd h₁ h₂

/-- Transport the separated list by minimality. The same conjugator
works for the entire list on each neighborhood. -/
theorem large_orbit_cover [CompactSpace X] (hmin : MulAction.IsMinimal G X)
    {L : ℕ} (w : Fin L → G) {x : X} (hx : Function.Injective (fun i => w i • x)) :
    ∃ (J : Type) (_ : Fintype J) (P U : J → Set X) (a : J → G),
      (∀ y : X, ∃ j, y ∈ P j) ∧ (∀ j, IsCompact (P j)) ∧
      (∀ j, IsOpen (U j)) ∧ (∀ j, P j ⊆ U j) ∧
      ∀ j, ∀ i k : Fin L, ∀ y ∈ U j, ∀ z ∈ U j,
        (a j * w i * (a j)⁻¹) • y = (a j * w k * (a j)⁻¹) • z → i = k := by
  obtain ⟨V,hxv,hv,hsep⟩ := separate_orbit w hx
  choose b hb using fun y => (minimal_iff_hits G X).mp hmin y V hv ⟨x,hxv⟩
  let U (y : X) := (fun z : X => b y • z) ⁻¹' V
  have ho (y : X) : IsOpen (U y) := hv.preimage (continuous_const_smul _)
  choose P hp hclosed hsub using fun y =>
    exists_mem_nhds_isClosed_subset ((ho y).mem_nhds (show y ∈ U y from hb y))
  have cov : Set.univ ⊆ ⋃ y, interior (P y) :=
    fun y _ => mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (hp y)⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun y => interior (P y))
    (fun _ => isOpen_interior) cov
  refine ⟨F, inferInstance, fun j => P j.val, fun j => U j.val, fun j => (b j.val)⁻¹,
    ?_, fun _ => (hclosed _).isCompact, fun _ => ho _, fun _ => hsub _, ?_⟩
  · intro y
    obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp (hF (mem_univ y))
    exact ⟨⟨z,hz⟩,interior_subset hy⟩
  · intro j i k y hy z hz e
    simp only [inv_inv,mul_smul] at e
    exact hsep i k (b j.val • y) hy (b j.val • z) hz (smul_left_cancel _ e)

end Paper8
