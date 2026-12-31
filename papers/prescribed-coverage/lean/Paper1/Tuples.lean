import Paper1.Actions
import Paper1.Flips
import Paper1.Ordinary

/-!
# Paper 1: tuples of homeomorphisms with fixed domains and ranges (Section 9.4)

Two clopen sides and finitely many pairs `D i`, `R i` of clopen subsets of opposite sides are fixed. A
point of the parameter space is a tuple of homeomorphisms `h i : D i → R i`. Each `h i` extends to an
involution of `X`. So a tuple gives an action of the free product of one two-element group per index, and
the parameter space is a closed subspace of the space of actions.
-/

namespace Paper1

open Topology TopologicalSpace

/-! ### Actions of the free product of two-element groups -/

section Generators

variable {I X : Type*} [TopologicalSpace X]

/-- An action of the free product is determined by the generators. -/
theorem Act.ext_of_generators {α β : Act (Flips I) X}
    (h : ∀ i x, α.map (Flips.of i) x = β.map (Flips.of i) x) : α = β :=
  Act.equivHom.injective (Flips.hom_ext fun i => Homeomorph.ext (h i))

/-- For convergence of actions it is enough to look at the generators. -/
theorem Act.tendsto_iff_generators [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    {ι : Type*} {l : Filter ι}
    {β : ι → Act (Flips I) X} {α : Act (Flips I) X} : Filter.Tendsto β l (𝓝 α) ↔
      ∀ i (E : Set X), IsClopen E →
        ∀ᶠ k in l, (β k).map (Flips.of i) ⁻¹' E = α.map (Flips.of i) ⁻¹' E := by
  rw [Act.tendsto_iff]
  refine ⟨fun h i => h (Flips.of i), fun h g => ?_⟩
  refine Flips.induction_on (p := fun g => ∀ E : Set X, IsClopen E →
    ∀ᶠ k in l, (β k).map g ⁻¹' E = α.map g ⁻¹' E) g ?_ h fun g g' ih ih' => ?_
  · refine fun E _ => Filter.Eventually.of_forall fun k => Set.ext fun x => ?_
    rw [Set.mem_preimage, Set.mem_preimage, Act.map_one, Act.map_one]
  · intro E hE
    have hE' : IsClopen (α.map g ⁻¹' E) := hE.preimage (α.map g).continuous
    filter_upwards [ih E hE, ih' _ hE'] with k h1 h2
    have h3 : ∀ γ : Act (Flips I) X, γ.map (g * g') ⁻¹' E = γ.map g' ⁻¹' (γ.map g ⁻¹' E) :=
      fun γ => Set.ext fun x => by rw [Set.mem_preimage, Act.map_mul]; rfl
    rw [h3, h3, h1, h2]

end Generators

/-! ### The involution of a homeomorphism between disjoint sets -/

section Swap

variable {X : Type*} [TopologicalSpace X] {D R : Set X}

open Classical in
/-- **The involution of a homeomorphism** `e : D → R` between disjoint sets. It is `e` on `D`, the inverse
of `e` on `R`, and the identity at the other points. -/
noncomputable def swap (e : D ≃ₜ R) (x : X) : X :=
  if hx : x ∈ D then e ⟨x, hx⟩ else if hx : x ∈ R then e.symm ⟨x, hx⟩ else x

theorem swap_left (e : D ≃ₜ R) {x : X} (hx : x ∈ D) : swap e x = e ⟨x, hx⟩ := dif_pos hx

theorem swap_right (hDR : Disjoint D R) (e : D ≃ₜ R) {x : X} (hx : x ∈ R) :
    swap e x = e.symm ⟨x, hx⟩ := (dif_neg (Set.disjoint_right.1 hDR hx)).trans (dif_pos hx)

theorem swap_outside (e : D ≃ₜ R) {x : X} (hD : x ∉ D) (hR : x ∉ R) : swap e x = x :=
  (dif_neg hD).trans (dif_neg hR)

theorem swap_mem_right (e : D ≃ₜ R) {x : X} (hx : x ∈ D) : swap e x ∈ R := by
  rw [swap_left e hx]
  exact (e _).2

theorem swap_mem_left (hDR : Disjoint D R) (e : D ≃ₜ R) {x : X} (hx : x ∈ R) : swap e x ∈ D := by
  rw [swap_right hDR e hx]
  exact (e.symm _).2

theorem swap_swap (hDR : Disjoint D R) (e : D ≃ₜ R) (x : X) : swap e (swap e x) = x := by
  by_cases hD : x ∈ D
  · have h1 : swap e x = e ⟨x, hD⟩ := swap_left e hD
    have h2 : swap e x ∈ R := swap_mem_right e hD
    rw [swap_right hDR e h2]
    have h3 : (⟨swap e x, h2⟩ : R) = e ⟨x, hD⟩ := Subtype.ext h1
    rw [h3, e.symm_apply_apply]
  · by_cases hR : x ∈ R
    · have h1 : swap e x = e.symm ⟨x, hR⟩ := swap_right hDR e hR
      have h2 : swap e x ∈ D := swap_mem_left hDR e hR
      rw [swap_left e h2]
      have h3 : (⟨swap e x, h2⟩ : D) = e.symm ⟨x, hR⟩ := Subtype.ext h1
      rw [h3, e.apply_symm_apply]
    · rw [swap_outside e hD hR, swap_outside e hD hR]

/-- A clopen set `E` has clopen preimages, computed on the three pieces. -/
theorem continuous_swap (hDR : Disjoint D R) (hD : IsClopen D) (hR : IsClopen R) (e : D ≃ₜ R) :
    Continuous (swap e) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hxD : x ∈ D
  · have h1 : ContinuousOn (swap e) D := by
      rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp e.continuous).congr fun y => (swap_left e y.2).symm
    exact h1.continuousAt (hD.2.mem_nhds hxD)
  · by_cases hxR : x ∈ R
    · have h1 : ContinuousOn (swap e) R := by
        rw [continuousOn_iff_continuous_restrict]
        exact (continuous_subtype_val.comp e.symm.continuous).congr fun y =>
          (swap_right hDR e y.2).symm
      exact h1.continuousAt (hR.2.mem_nhds hxR)
    · refine continuousAt_id.congr ?_
      filter_upwards [hD.compl.2.mem_nhds hxD, hR.compl.2.mem_nhds hxR] with y h1 h2
      exact (swap_outside e h1 h2).symm

/-- The involution as a homeomorphism of `X`. -/
noncomputable def swapHomeomorph (hDR : Disjoint D R) (hD : IsClopen D) (hR : IsClopen R)
    (e : D ≃ₜ R) : X ≃ₜ X where
  toFun := swap e
  invFun := swap e
  left_inv := swap_swap hDR e
  right_inv := swap_swap hDR e
  continuous_toFun := continuous_swap hDR hD hR e
  continuous_invFun := continuous_swap hDR hD hR e

end Swap

/-! ### Fixed sides, domains and ranges -/

/-- **The fixed data of Section 9.4**: two disjoint clopen sides `A` and `B`, and for each index clopen
subsets `D i` and `R i` of opposite sides. The vertices are the points of `A ∪ B`. -/
structure SideData (I X : Type*) [TopologicalSpace X] where
  /-- The first side. -/
  A : Set X
  /-- The second side. -/
  B : Set X
  /-- The domains. -/
  D : I → Set X
  /-- The ranges. -/
  R : I → Set X
  isClopen_A : IsClopen A
  isClopen_B : IsClopen B
  disjoint : Disjoint A B
  isClopen_D : ∀ i, IsClopen (D i)
  isClopen_R : ∀ i, IsClopen (R i)
  opposite : ∀ i, D i ⊆ A ∧ R i ⊆ B ∨ D i ⊆ B ∧ R i ⊆ A

namespace SideData

variable {I X : Type*} [TopologicalSpace X] (S : SideData I X)

theorem disjoint_DR (i : I) : Disjoint (S.D i) (S.R i) := by
  rcases S.opposite i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact S.disjoint.mono h1 h2
  · exact S.disjoint.symm.mono h1 h2

/-- **The parameter space**: the tuples of homeomorphisms `h i : D i → R i`. -/
def Tuples : Type _ := ∀ i, S.D i ≃ₜ S.R i

/-- The maps and their inverses. -/
def Tuples.maps {S : SideData I X} (h : S.Tuples) (i : I) : C(S.D i, S.R i) × C(S.R i, S.D i) :=
  (⟨h i, (h i).continuous⟩, ⟨(h i).symm, (h i).symm.continuous⟩)

/-- The topology of uniform convergence of the maps and of their inverses. -/
instance : TopologicalSpace S.Tuples := TopologicalSpace.induced Tuples.maps inferInstance

theorem isInducing_maps : IsInducing (Tuples.maps : S.Tuples → _) := ⟨rfl⟩

/-- Convergence of tuples is uniform convergence of the maps and of their inverses, in terms of a metric. -/
theorem tendsto_iff_uniform {X : Type*} [MetricSpace X] [CompactSpace X] (S : SideData I X) {ι : Type*}
    {l : Filter ι} {h' : ι → S.Tuples} {h : S.Tuples} : Filter.Tendsto h' l (𝓝 h) ↔
      ∀ i, TendstoUniformly (fun k d => h' k i d) (fun d => h i d) l ∧
        TendstoUniformly (fun k r => (h' k i).symm r) (fun r => (h i).symm r) l := by
  haveI : ∀ i, CompactSpace (S.D i) := fun i =>
    isCompact_iff_compactSpace.1 (S.isClopen_D i).1.isCompact
  haveI : ∀ i, CompactSpace (S.R i) := fun i =>
    isCompact_iff_compactSpace.1 (S.isClopen_R i).1.isCompact
  rw [S.isInducing_maps.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun i => ?_
  rw [Prod.tendsto_iff, ContinuousMap.tendsto_iff_tendstoUniformly,
    ContinuousMap.tendsto_iff_tendstoUniformly]
  exact Iff.rfl

/-- **The labels of a tuple**, as partial homeomorphisms of `X`. -/
noncomputable def label (h : S.Tuples) (i : I) : PartialHomeomorph X X where
  toFun := swap (h i)
  invFun := swap (h i)
  source := S.D i
  target := S.R i
  map_source' _ hx := swap_mem_right (h i) hx
  map_target' _ hx := swap_mem_left (S.disjoint_DR i) (h i) hx
  left_inv' x _ := swap_swap (S.disjoint_DR i) (h i) x
  right_inv' x _ := swap_swap (S.disjoint_DR i) (h i) x
  continuousOn_toFun :=
    (continuous_swap (S.disjoint_DR i) (S.isClopen_D i) (S.isClopen_R i) (h i)).continuousOn
  continuousOn_invFun :=
    (continuous_swap (S.disjoint_DR i) (S.isClopen_D i) (S.isClopen_R i) (h i)).continuousOn

/-- On its domain the label is the given homeomorphism. -/
theorem label_apply (h : S.Tuples) {i : I} {x : X} (hx : x ∈ S.D i) :
    S.label h i x = h i ⟨x, hx⟩ := swap_left (h i) hx

/-! ### The action of the free product -/

/-- **The action of the free product** of one two-element group per index, by the involutions of the
tuple. -/
noncomputable def action (h : S.Tuples) : Act (Flips I) X :=
  Act.equivHom.symm (Flips.lift (fun i =>
    swapHomeomorph (S.disjoint_DR i) (S.isClopen_D i) (S.isClopen_R i) (h i))
    fun i => Homeomorph.ext (swap_swap (S.disjoint_DR i) (h i)))

theorem action_of (h : S.Tuples) (i : I) (x : X) :
    (S.action h).map (Flips.of i) x = swap (h i) x :=
  congrArg (fun f : X ≃ₜ X => f x) (Flips.lift_of (fun i =>
    swapHomeomorph (S.disjoint_DR i) (S.isClopen_D i) (S.isClopen_R i) (h i)) _ i)

theorem action_injective : Function.Injective S.action := by
  intro h h' e
  refine funext fun i => Homeomorph.ext fun d => Subtype.ext ?_
  have h1 := S.action_of h i d
  rw [e, S.action_of h' i d, swap_left _ d.2, swap_left _ d.2] at h1
  exact h1.symm

/-- The actions that come from a tuple. -/
def IsTupleAction (α : Act (Flips I) X) : Prop :=
  ∀ i, (∀ x ∈ S.D i, α.map (Flips.of i) x ∈ S.R i) ∧
    (∀ x ∈ S.R i, α.map (Flips.of i) x ∈ S.D i) ∧
    ∀ x, x ∉ S.D i → x ∉ S.R i → α.map (Flips.of i) x = x

theorem range_action : Set.range S.action = {α | S.IsTupleAction α} := by
  ext α
  constructor
  · rintro ⟨h, rfl⟩ i
    simp only [S.action_of]
    exact ⟨fun x hx => swap_mem_right (h i) hx, fun x hx =>
      swap_mem_left (S.disjoint_DR i) (h i) hx, fun x h1 h2 => swap_outside (h i) h1 h2⟩
  · intro hα
    have hinv : ∀ i x, α.map (Flips.of i) (α.map (Flips.of i) x) = x := fun i x => by
      rw [← Act.map_mul, Flips.of_mul_of, Act.map_one]
    let h : S.Tuples := fun i =>
      { toFun := fun d => ⟨α.map (Flips.of i) d, (hα i).1 d d.2⟩
        invFun := fun r => ⟨α.map (Flips.of i) r, (hα i).2.1 r r.2⟩
        left_inv := fun d => Subtype.ext (hinv i d)
        right_inv := fun r => Subtype.ext (hinv i r)
        continuous_toFun := ((α.map _).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((α.map _).continuous.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨h, Act.ext_of_generators fun i x => ?_⟩
    rw [S.action_of]
    by_cases hD : x ∈ S.D i
    · exact swap_left (h i) hD
    · by_cases hR : x ∈ S.R i
      · exact swap_right (S.disjoint_DR i) (h i) hR
      · rw [swap_outside (h i) hD hR, (hα i).2.2 x hD hR]

variable [CompactSpace X]

/-- Convergence of tuples is convergence of the actions. -/
theorem tendsto_action_iff [MetrizableSpace X] [ZeroDimensionalSpace X] {l : Filter S.Tuples} {h : S.Tuples} :
    Filter.Tendsto id l (𝓝 h) ↔ Filter.Tendsto S.action l (𝓝 (S.action h)) := by
  haveI : ∀ i, CompactSpace (S.D i) := fun i =>
    isCompact_iff_compactSpace.1 (S.isClopen_D i).1.isCompact
  haveI : ∀ i, CompactSpace (S.R i) := fun i =>
    isCompact_iff_compactSpace.1 (S.isClopen_R i).1.isCompact
  rw [S.isInducing_maps.tendsto_nhds_iff, tendsto_pi_nhds, Act.tendsto_iff_generators]
  refine forall_congr' fun i => ?_
  rw [Prod.tendsto_iff, Act.tendsto_clopen_iff, Act.tendsto_clopen_iff]
  have hact : ∀ (h' : S.Tuples) (E : Set X),
      (S.action h').map (Flips.of i) ⁻¹' E = swap (h' i) ⁻¹' E := fun h' E =>
    Set.ext fun x => by rw [Set.mem_preimage, S.action_of]; rfl
  simp only [hact]
  constructor
  · rintro ⟨h1, h2⟩ E hE
    filter_upwards [h1 _ (hE.preimage continuous_subtype_val),
      h2 _ (hE.preimage continuous_subtype_val)] with h' h3 h4
    ext x
    rw [Set.mem_preimage, Set.mem_preimage]
    by_cases hD : x ∈ S.D i
    · rw [swap_left _ hD, swap_left _ hD]
      exact Set.ext_iff.1 h3 ⟨x, hD⟩
    · by_cases hR : x ∈ S.R i
      · rw [swap_right (S.disjoint_DR i) _ hR, swap_right (S.disjoint_DR i) _ hR]
        exact Set.ext_iff.1 h4 ⟨x, hR⟩
      · rw [swap_outside _ hD hR, swap_outside _ hD hR]
  · intro h1
    constructor
    · intro E hE
      have hE' : IsClopen (Subtype.val '' E) := ⟨(S.isClopen_R i).1.isClosedMap_subtype_val _ hE.1,
        (S.isClopen_R i).2.isOpenMap_subtype_val _ hE.2⟩
      filter_upwards [h1 _ hE'] with h' h2
      ext d
      have h3 := Set.ext_iff.1 h2 d
      rw [Set.mem_preimage, Set.mem_preimage, swap_left _ d.2, swap_left _ d.2,
        Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image] at h3
      exact h3
    · intro E hE
      have hE' : IsClopen (Subtype.val '' E) := ⟨(S.isClopen_D i).1.isClosedMap_subtype_val _ hE.1,
        (S.isClopen_D i).2.isOpenMap_subtype_val _ hE.2⟩
      filter_upwards [h1 _ hE'] with h' h2
      ext r
      have h3 := Set.ext_iff.1 h2 r
      rw [Set.mem_preimage, Set.mem_preimage, swap_right (S.disjoint_DR i) _ r.2,
        swap_right (S.disjoint_DR i) _ r.2, Subtype.val_injective.mem_set_image,
        Subtype.val_injective.mem_set_image] at h3
      exact h3

theorem isInducing_action [MetrizableSpace X] [ZeroDimensionalSpace X] : IsInducing S.action := by
  refine isInducing_iff_nhds.2 fun h => le_antisymm ?_ ?_
  · exact Filter.tendsto_iff_comap.1 (S.tendsto_action_iff.1 Filter.tendsto_id)
  · exact S.tendsto_action_iff.2 Filter.tendsto_comap

/-- **The parameter space is a closed subspace of the space of actions.** -/
theorem isClosedEmbedding_action [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    IsClosedEmbedding S.action := by
  refine ⟨⟨S.isInducing_action, S.action_injective⟩, ?_⟩
  rw [S.range_action]
  have hcont : ∀ g (x : X), Continuous fun α : Act (Flips I) X => α.map g x := fun g x =>
    (continuous_eval_const x).comp (Act.continuous_map g)
  have e : {α | S.IsTupleAction α} = ⋂ i,
      ((⋂ x ∈ S.D i, {α : Act (Flips I) X | α.map (Flips.of i) x ∈ S.R i}) ∩
        ((⋂ x ∈ S.R i, {α : Act (Flips I) X | α.map (Flips.of i) x ∈ S.D i}) ∩
          ⋂ x, ⋂ (_ : x ∉ S.D i) (_ : x ∉ S.R i),
            {α : Act (Flips I) X | α.map (Flips.of i) x = x})) := by
    ext α
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [e]
  refine isClosed_iInter fun i => ?_
  refine (isClosed_biInter fun x _ => (S.isClopen_R i).1.preimage (hcont _ x)).inter ?_
  refine (isClosed_biInter fun x _ => (S.isClopen_D i).1.preimage (hcont _ x)).inter ?_
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (hcont _ x) continuous_const

/-- **The parameter space is Polish.** -/
instance [Countable I] [MetrizableSpace X] [ZeroDimensionalSpace X] : PolishSpace S.Tuples :=
  S.isClosedEmbedding_action.polishSpace

end SideData

end Paper1
