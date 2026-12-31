import Paper8.FiberReduction
import Mathlib.Topology.ShrinkingLemma

/-! §§8.4–8.6. Descend a whole fiber into one cell, and turn a
possibly infinite relatively open cover into a finite ambient cover.
Compactness is used before thickening the disjoint moved pieces. -/

open Set Topology
namespace Paper8.Fiber
variable {G X P Z : Type} [Group G] [MetricSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MetricSpace P] [CompactSpace P] [MetricSpace Z] [CompactSpace Z]

/-- Every point in this set has its whole fiber inside L. -/
def descend (τ : Z → P) (L : Set Z) := (τ '' Lᶜ)ᶜ

omit [CompactSpace P] in
theorem open_descend {τ : Z → P} (hc : Continuous τ) {L : Set Z} (ho : IsOpen L) :
    IsOpen (descend τ L) :=
  (ho.isClosed_compl.isCompact.image hc).isClosed.isOpen_compl

omit [MetricSpace P] [MetricSpace Z] [CompactSpace P] [CompactSpace Z] in
theorem whole {τ : Z → P} {L : Set Z} {p : P}
    (hp : p ∈ descend τ L) {z : Z} (he : τ z = p) : z ∈ L := by
  by_contra h
  exact hp ⟨z,h,he⟩

omit [MetricSpace P] [MetricSpace Z] [CompactSpace P] [CompactSpace Z] in
theorem descends {τ : Z → P} {L : Set Z} {p : P} {z : Z} (hz : z ∈ L) (he : τ z = p)
    (hs : (τ ⁻¹' {p}).Subsingleton) : p ∈ descend τ L := by
  rintro ⟨w,hw,eq⟩
  exact hw (hs he eq ▸ hz)

/-- Shrink the source cover before separating the images. The open
sets in the conclusion are open in all of X. -/
theorem thicken {J : Type} (U : J → Set P) (g : J → G) (e : P → X) (hc : Continuous e)
    (ho : ∀ j, IsOpen (U j)) (cov : ∀ x : P, ∃ j, x ∈ U j)
    {V : Set X} (hv : IsOpen V) (inside : ∀ j x, x ∈ U j → g j • e x ∈ V)
    (sep : ∀ i j x y, x ∈ U i → y ∈ U j → g i • e x = g j • e y → i = j) :
    ComparesOn G (range e) V := by
  classical
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr (cov x))
  let T (a : F) := U a.val
  have cover : univ ⊆ ⋃ a, T a := by
    intro x hx
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩
  obtain ⟨B,covB,hB,sub⟩ := exists_subset_iUnion_closed_subset isClosed_univ
    (show ∀ a, IsOpen (T a) from fun a => ho _) (fun _ _ => toFinite _) cover
  let A (a : F) := (fun x => g a.val • e x) '' B a
  have ha (a : F) : IsCompact (A a) :=
    (hB a).isCompact.image ((continuous_const_smul _).comp hc)
  have dis : (univ : Set F).PairwiseDisjoint (fun a => 𝓝ˢ (A a)) := by
    intro i _ j _ ne
    apply SeparatedNhds.disjoint_nhdsSet
    apply SeparatedNhds.of_isCompact_isCompact (ha i) (ha j)
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,eq⟩
    exact ne (Subtype.ext (sep _ _ _ _ (sub i hx) (sub j hz) eq.symm))
  obtain ⟨R,hr,hd⟩ := dis.exists_mem_filter (toFinite _)
  choose W hw inc subW using fun a => mem_nhdsSet_iff_exists.mp (hr a)
  let D (a : F) := (fun x : X => g a.val • x) ⁻¹' (W a ∩ V)
  refine ⟨F,inferInstance,D,fun a => g a.val,fun a =>
    ((hw _).inter hv).preimage (continuous_const_smul _),?_,fun _ _ h => h.2,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,hx⟩ := mem_iUnion.mp (covB (mem_univ x))
    exact ⟨a,inc _ ⟨x,hx,rfl⟩,inside _ x (sub a hx)⟩
  · intro i j x z hx hz eq
    by_contra ne
    have hm : g i.val • x ∈ R i := subW i hx.1
    rw [eq] at hm
    exact Set.disjoint_left.mp (hd (mem_univ i) (mem_univ j) ne) hm (subW _ hz.1)

end Paper8.Fiber
