import FiniteDeadlines.Patterns

/-! §3.2. Invariant residual sets and the zero-one law for Borel schedules. -/
open Set Filter Topology MulAction
open scoped Classical
noncomputable section
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

def TransitiveOpens (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ x ∈ U, ∃ g : G, g • x ∈ V

theorem MinimalOrbits.transitive (h : MinimalOrbits G X) : TransitiveOpens G X := by
  rintro _ V _ o ⟨x,hx⟩ ne
  obtain ⟨_,⟨g,rfl⟩,mem⟩ := (h x).exists_mem_open o ne
  exact ⟨x,hx,g,mem⟩

variable [Countable G]
theorem Binary.transitive [Infinite G] : TransitiveOpens G (Binary.part G) := by
  rintro U V op oq ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨D,hd⟩ := sub_cylinder op hx
  obtain ⟨F,hf⟩ := sub_cylinder oq hy
  obtain ⟨g,out⟩ := ((F ×ˢ D).image (fun p => p.1 * p.2⁻¹)).finite_toSet.exists_notMem
  let S := D ∪ F.image (g⁻¹ * ·)
  let f (i : G) := if i ∈ D then x.val i else y.val (g*i)
  obtain ⟨z,hz⟩ := prescribe S f
  refine ⟨z,hd z (fun i hi => ?_),g,hf _ (fun j hj => ?_)⟩
  · rw [hz i (Finset.mem_union_left _ hi)]
    exact ite_eq_left hi
  have ne : g⁻¹*j ∉ D := by
    intro h
    apply out
    exact Finset.mem_image.mpr ⟨(j,g⁻¹*j),Finset.mem_product.mpr ⟨hj,h⟩,by simp⟩
  change z.val (g⁻¹*j) = y.val j
  rw [hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))]
  simp [f,ne]

def StableSet (G : Type*) [Group G] [MulAction G X] (S : Set X) :=
  ∀ g : G, ∀ x ∈ S, g • x ∈ S

variable [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

theorem invariant_core (G : Type*) [Group G] [MulAction G X] [Countable G]
    [ContinuousConstSMul G X] {p : X → Prop} (h : ∀ᶠ x in residual X, p x) :
    ∃ S : Set X, MeasurableSet S ∧ S ∈ residual X ∧ StableSet G S ∧ ∀ x ∈ S, p x := by
  obtain ⟨T,o,d,c,sub⟩ := mem_residual_iff.mp h
  have good : ⋂₀ T ∈ residual X := mem_residual_iff.mpr ⟨T,o,d,c,Subset.rfl⟩
  let S := {x : X | ∀ g : G, g • x ∈ ⋂₀ T}
  have m : MeasurableSet (⋂₀ T) := MeasurableSet.sInter c fun i hi => (o i hi).measurableSet
  refine ⟨S,(Measurable.forall fun g : G =>
    m.mem.comp (continuous_const_smul g).measurable).setOf,?_,?_,?_⟩
  · exact eventually_countable_forall.mpr fun g : G =>
      (tendsto_residual_of_isOpenMap (continuous_const_smul g) (isOpenMap_smul g)).eventually good
  · intro g x hx k
    rw [← mul_smul]
    exact hx _
  intro x hx
  exact sub (by simpa only [one_smul] using hx 1)

variable [Nonempty X] [BaireSpace X]

theorem constant_residual (trans : TransitiveOpens G X) {f : X → ℕ} (mf : Measurable f)
    (inv : ∀ (g : G) x, f (g • x) = f x) : ∃ n, ∀ᶠ x in residual X, f x = n := by
  have exists_big : ∃ n, ¬ IsMeagre {x | f x = n} := by
    by_contra! tiny
    have h : ∀ᶠ x in residual X, ∀ n, f x ≠ n := eventually_countable_forall.mpr tiny
    obtain ⟨x,hx⟩ := (dense_of_mem_residual h).nonempty
    exact hx _ rfl
  obtain ⟨n,big⟩ := exists_big
  obtain ⟨V,o,ne,come⟩ := open_patch (measurableSet_eq_fun mf measurable_const) big
  let A := ⋃ g : G, {x : X | g • x ∈ V}
  have op : IsOpen A := isOpen_iUnion fun g => o.preimage (continuous_const_smul g)
  have dense : Dense A := by
    rw [dense_iff_inter_open]
    intro U u hu
    obtain ⟨x,hx,g,hg⟩ := trans U V u o hu ne
    exact ⟨x,hx,mem_iUnion.mpr ⟨g,hg⟩⟩
  have ha : A ∈ residual X := mem_residual_iff.mpr ⟨{A},by simpa using op,by simpa using dense,
    countable_singleton _,by simp⟩
  refine ⟨n,?_⟩
  filter_upwards [ha,good_translates (G := G) come] with x hx good
  obtain ⟨g,hg⟩ := mem_iUnion.mp hx
  rw [← inv g x]
  exact good g hg

end FiniteDeadlines
