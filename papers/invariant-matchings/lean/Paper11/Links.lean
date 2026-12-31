import Mathlib.Topology.Homeomorph.Lemmas
import Paper11.Fill
import Paper11.OneCell

/-!
# Paper 11: matchings between two copies of one space (Section 7.4)

Many edges of the construction join `f z` to `g z`, where `f` and `g` embed one space `Z` as two disjoint clopen sets. Such a matching is a swap of the two
sets. It carries the charge if the two embeddings pull the charge back to the same charge on `Z`. We also extend an involution of a clopen part by the
identity, and we add the charges of the pieces of a disjoint union.
-/

namespace Paper11

open Set Function Topology

/-- An embedding with clopen range. -/
structure ClopenEmb {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] (f : Z → X) : Prop where
  emb : IsOpenEmbedding f
  closed : IsClosed (range f)

namespace ClopenEmb

variable {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y] {f : Z → X}

theorem cont (h : ClopenEmb f) : Continuous f := h.emb.continuous
theorem inj (h : ClopenEmb f) : Injective f := h.emb.injective
theorem isClopen_range (h : ClopenEmb f) : IsClopen (range f) := ⟨h.closed, h.emb.isOpen_range⟩

theorem isClopen_image (h : ClopenEmb f) {U : Set Z} (hU : IsClopen U) : IsClopen (f '' U) :=
  ⟨(IsClosedEmbedding.isClosedMap ⟨h.emb.isEmbedding, h.closed⟩) _ hU.1, h.emb.isOpenMap _ hU.2⟩

theorem comp {g : Y → Z} (h : ClopenEmb f) (hg : ClopenEmb g) : ClopenEmb (f ∘ g) :=
  ⟨h.emb.comp hg.emb, by rw [range_comp]; exact (h.isClopen_image hg.isClopen_range).1⟩

theorem of_homeo (e : Z ≃ₜ X) : ClopenEmb e := ⟨e.isOpenEmbedding, by rw [e.surjective.range_eq]; exact isClosed_univ⟩

theorem sigmaMk {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] (i : ι) : ClopenEmb (Sigma.mk i : A i → Σ i, A i) :=
  ⟨IsOpenEmbedding.sigmaMk, IsClosedEmbedding.sigmaMk.isClosed_range⟩

theorem subtypeVal {S : Set X} (hS : IsClopen S) : ClopenEmb (Subtype.val : S → X) :=
  ⟨hS.2.isOpenEmbedding_subtypeVal, by rw [Subtype.range_coe]; exact hS.1⟩

theorem prodMap_id {T : Type*} [TopologicalSpace T] (h : ClopenEmb f) : ClopenEmb (Prod.map f (id : T → T)) :=
  ⟨h.emb.prodMap IsOpenEmbedding.id, by rw [range_prodMap, range_id]; exact h.closed.prod isClosed_univ⟩

theorem prodMk {T : Type*} [TopologicalSpace T] [DiscreteTopology T] (t : T) : ClopenEmb (Prod.mk t : Z → T × Z) := by
  have h1 : range (Prod.mk t : Z → T × Z) = {t} ×ˢ univ := by ext ⟨a, z⟩; simp [eq_comm]
  refine ⟨⟨isEmbedding_prodMkRight t, by rw [h1]; exact (isOpen_discrete _).prod isOpen_univ⟩, by rw [h1]; exact (isClosed_discrete _).prod isClosed_univ⟩

end ClopenEmb

section Link

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f g : Z → X}

open Classical in
/-- The matching that joins `f z` to `g z`. -/
noncomputable def link (f g : Z → X) (x : X) : X :=
  if h : ∃ z, f z = x then g h.choose else if h : ∃ z, g z = x then f h.choose else x

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem link_left (hf : Injective f) (z : Z) : link f g (f z) = g z := by
  have h : ∃ z', f z' = f z := ⟨z, rfl⟩
  rw [link, dite_eq_left h]
  exact congrArg g (hf h.choose_spec)

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem link_right (hg : Injective g) (hd : ∀ z z', f z ≠ g z') (z : Z) : link f g (g z) = f z := by
  have h : ∃ z', g z' = g z := ⟨z, rfl⟩
  rw [link, dite_eq_right fun ⟨z', hz⟩ => hd z' z hz, dite_eq_left h]
  exact congrArg f (hg h.choose_spec)

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem link_off {x : X} (h : x ∉ range f) (h' : x ∉ range g) : link f g x = x := by
  rw [link, dite_eq_right (show ¬ ∃ z, f z = x from h), dite_eq_right (show ¬ ∃ z, g z = x from h')]

/-- **The matching is a swap of the two copies.** -/
theorem isSwap_link (hf : ClopenEmb f) (hg : ClopenEmb g) (hd : ∀ z z', f z ≠ g z') : IsSwap (range f) (range g) (link f g) := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, ?_, ?_, fun x h h' => link_off h h'⟩
  · by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [hf.emb.continuousAt_iff.symm]
      exact (hg.cont.congr fun z => (link_left hf.inj z).symm).continuousAt
    · by_cases h' : x ∈ range g
      · obtain ⟨z, rfl⟩ := h'
        rw [hg.emb.continuousAt_iff.symm]
        exact (hf.cont.congr fun z => (link_right hg.inj hd z).symm).continuousAt
      · refine continuousAt_id.congr ?_
        filter_upwards [hf.closed.isOpen_compl.mem_nhds h, hg.closed.isOpen_compl.mem_nhds h'] with y hy hy'
        exact (link_off hy hy').symm
  · by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [link_left hf.inj, link_right hg.inj hd]
    · by_cases h' : x ∈ range g
      · obtain ⟨z, rfl⟩ := h'
        rw [link_right hg.inj hd, link_left hf.inj]
      · rw [link_off h h', link_off h h']
  · rintro _ ⟨z, rfl⟩; exact ⟨z, (link_left hf.inj z).symm⟩
  · rintro _ ⟨z, rfl⟩; exact ⟨z, (link_right hg.inj hd z).symm⟩

theorem link_preimage (hf : ClopenEmb f) (hg : ClopenEmb g) (hd : ∀ z z', f z ≠ g z') (V : Set Z) : link f g ⁻¹' (f '' V) = g '' V := by
  have h := isSwap_link hf hg hd
  rw [h.preimage_eq, image_image]
  exact image_congr fun z _ => link_left hf.inj z

/-- The matching carries a charge if the two embeddings pull it back to the same charge. -/
theorem carries_link {G : Type*} [AddCommGroup G] {κ κ' : Charge X G} (hf : ClopenEmb f) (hg : ClopenEmb g) (hd : ∀ z z', f z ≠ g z')
    (h : ∀ V, IsClopen V → κ' (g '' V) = κ (f '' V)) : Carries κ κ' (range f) (link f g) := fun U hU hUc => by
  have h1 : U = f '' (f ⁻¹' U) := by rw [image_preimage_eq_inter_range, inter_eq_left.2 hU]
  rw [h1, link_preimage hf hg hd, ← h1]
  exact (h _ (hUc.preimage hf.cont)).trans (by rw [← h1])

/-- Two neighbors by the matching have one parameter. -/
theorem link_cases (hf : ClopenEmb f) (hg : ClopenEmb g) (hd : ∀ z z', f z ≠ g z') {x : X} (hx : x ∈ range f ∪ range g) :
    ∃ z, (x = f z ∧ link f g x = g z) ∨ (x = g z ∧ link f g x = f z) := by
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact ⟨z, Or.inl ⟨rfl, link_left hf.inj z⟩⟩
  · exact ⟨z, Or.inr ⟨rfl, link_right hg.inj hd z⟩⟩

end Link

section Extend

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : Z → X}

open Classical in
/-- The map `t` of the part `f`, extended by the identity. -/
noncomputable def extendBy (f : Z → X) (t : Z → Z) (x : X) : X := if h : ∃ z, f z = x then f (t h.choose) else x

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem extendBy_apply (hf : Injective f) (t : Z → Z) (z : Z) : extendBy f t (f z) = f (t z) := by
  have h : ∃ z', f z' = f z := ⟨z, rfl⟩
  rw [extendBy, dite_eq_left h]
  exact congrArg (f ∘ t) (hf h.choose_spec)

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem extendBy_off (t : Z → Z) {x : X} (h : x ∉ range f) : extendBy f t x = x := dite_eq_right h

theorem continuous_extendBy (hf : ClopenEmb f) {t : Z → Z} (ht : Continuous t) : Continuous (extendBy f t) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x ∈ range f
  · obtain ⟨z, rfl⟩ := h
    rw [hf.emb.continuousAt_iff.symm]
    exact ((hf.cont.comp ht).congr fun z => (extendBy_apply hf.inj t z).symm).continuousAt
  · refine continuousAt_id.congr ?_
    filter_upwards [hf.closed.isOpen_compl.mem_nhds h] with y hy
    exact (extendBy_off t hy).symm

omit [TopologicalSpace X] [TopologicalSpace Z] in
/-- An involution of the part stays one. -/
theorem isInv_extendBy (hf : Injective f) {s : Set Z} {t : Z → Z} (ht : IsInv s t) : IsInv (f '' s) (extendBy f t) := by
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [extendBy_apply hf, extendBy_apply hf, ht.invol]
    · rw [extendBy_off t h, extendBy_off t h]
  · rintro _ ⟨z, hz, rfl⟩
    rw [extendBy_apply hf]
    exact mem_image_of_mem f (ht.maps z hz)
  · by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [extendBy_apply hf, ht.off z fun hz => hx (mem_image_of_mem f hz)]
    · exact extendBy_off t h

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem extendBy_preimage (hf : Injective f) (t : Z → Z) (V : Set Z) : extendBy f t ⁻¹' (f '' V) = f '' (t ⁻¹' V) := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [mem_preimage, extendBy_apply hf] at hx
      exact mem_image_of_mem f (show t z ∈ V from (hf.mem_set_image).1 hx)
    · rw [mem_preimage, extendBy_off t h] at hx
      obtain ⟨z, -, rfl⟩ := hx
      exact absurd (mem_range_self z) h
  · rintro ⟨z, hz, rfl⟩
    rw [mem_preimage, extendBy_apply hf]
    exact mem_image_of_mem f hz

end Extend

section Sum

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommGroup G]

/-- The sum of finitely many charges. -/
def Charge.sum {X : Type*} [TopologicalSpace X] (κ : ι → Charge X G) : Charge X G :=
  ⟨fun U => ∑ i, κ i U, fun U V hU hV h => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (κ i).union hU hV h⟩

theorem Charge.sum_apply {X : Type*} [TopologicalSpace X] (κ : ι → Charge X G) (U : Set X) : Charge.sum κ U = ∑ i, κ i U := rfl

variable {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

/-- **The charge of a disjoint union.** -/
def Charge.sigma (κ : ∀ i, Charge (A i) G) : Charge (Σ i, A i) G :=
  ⟨fun U => ∑ i, κ i (Sigma.mk i ⁻¹' U), fun U V hU hV h => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [preimage_union, (κ i).union (hU.preimage continuous_sigmaMk) (hV.preimage continuous_sigmaMk) (h.preimage _)]⟩

theorem Charge.sigma_apply (κ : ∀ i, Charge (A i) G) (U : Set (Σ i, A i)) : Charge.sigma κ U = ∑ i, κ i (Sigma.mk i ⁻¹' U) := rfl

theorem Charge.sigma_image (κ : ∀ i, Charge (A i) G) (i : ι) (U : Set (A i)) : Charge.sigma κ (Sigma.mk i '' U) = κ i U := by
  classical
  rw [Charge.sigma_apply, Fintype.sum_eq_single i, preimage_image_eq U sigma_mk_injective]
  intro j hj
  have h1 : (Sigma.mk j ⁻¹' (Sigma.mk i '' U) : Set (A j)) = ∅ := by
    ext z
    refine iff_of_false ?_ (notMem_empty z)
    rintro ⟨z', -, h⟩
    exact hj (congrArg Sigma.fst h).symm
  rw [h1, (κ j).empty]

variable {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]

/-- A disjoint union of filling pairs is filling on each piece. -/
theorem FillsOn.sigma {κ : ∀ i, Charge (A i) (F × Γ)} {i : ι} {S : Set (A i)} (h : FillsOn (κ i) S) : FillsOn (Charge.sigma κ) (Sigma.mk i '' S) := by
  have hc := ClopenEmb.sigmaMk (A := A) i
  refine FillsOn.image hc.inj hc.cont (fun U hU => hc.isClopen_image hU) (h.congr fun U _ _ => ?_)
  rw [Charge.pull_apply, Charge.sigma_image]

end Sum

end Paper11
