import Paper9.OrbitGRatio
import Paper9.TowerSlots
import Paper9.AFLocallyFinite

/-! # Supporting claims in §§4, 7, 9 and 10 -/
open Set MeasureTheory
namespace Paper9.Edition

-- Compact slices for §4.1, even if the ambient space is noncompact.
theorem finite_proper {G X : Type} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [T2Space X]
    (D : Subgroup G) (fin : (D : Set G).Finite) :
    (Germ.subgroup X D fin).Proper := by
  constructor
  intro K hK
  have eq : {p : X × X | p.1 ∈ K ∧ (Germ.subgroup X D fin).r p.1 p.2} =
      ⋃ g ∈ (D : Set G), (fun x : X => (x, g • x)) '' K := by
    ext p
    constructor
    · rintro ⟨h,g,hg,he⟩
      exact mem_iUnion₂.mpr ⟨g,hg,p.1,h,Prod.ext rfl he⟩
    · intro h
      obtain ⟨g,hg,x,hx,rfl⟩ := mem_iUnion₂.mp h
      exact ⟨hx,g,hg,rfl⟩
  rw [eq]
  exact fin.isCompact_biUnion (fun g _ => hK.image
    (continuous_id.prodMk (continuous_const_smul g)))

-- The countable-union step in H.
theorem free_test {G X : Type} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} :
    (∀ g : G, g ≠ 1 → μ {x : X | g • x = x} = 0) ↔
    ∀ᵐ x : X ∂μ, ∀ g : G, g • x = x → g = 1 := by
  rw [ae_all_iff]
  constructor
  · intro h g
    by_cases e : g = 1
    · exact Filter.Eventually.of_forall (fun _ _ => e)
    · apply ae_iff.mpr
      simpa [e] using h g e
  · intro h g hg
    simpa [hg] using ae_iff.mp (h g)

open TopologicalSpace Topology Filter

-- A chart is specified by a homeomorphism and its compact open source.
open Germ in
theorem compact_charts {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    {E : Tame X} {A : Atlas E univ} (h : A.Full) :
    ∃ J : Set (H X × Set X), J.Countable ∧
      (∀ a ∈ J, IsCompact a.2 ∧ IsOpen a.2 ∧ IsCompact (a.1 '' a.2) ∧
        IsOpen (a.1 '' a.2) ∧ ∀ x ∈ a.2, A.has a.1 x) ∧
      ∀ x y, E.r x y → ∃ a ∈ J, x ∈ a.2 ∧ a.1 x = y := by
  obtain ⟨D,cd,ok,cover⟩ := chart_cover h
  obtain ⟨B,cl,cb,basis⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  let L := {U ∈ B | IsCompact U}
  have cL : L.Countable := cb.mono fun _ m => m.1
  refine ⟨D ×ˢ L,cd.prod cL,?_,?_⟩
  · rintro ⟨f,U⟩ ⟨hf,hB,c⟩
    have o : IsOpen U := basis.isOpen hB
    exact ⟨c,o,c.image f.continuous,f.isOpenMap _ o,fun x _ => ok f hf x⟩
  · intro x y r
    obtain ⟨f,hf,e⟩ := cover _ _ r
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    obtain ⟨U,hU,xu,sub⟩ := basis.mem_nhds_iff.mp hx
    have clo : IsClopen U := cl hU
    exact ⟨(f,U),⟨hf,hU,hK.of_isClosed_subset clo.1 sub⟩,xu,e⟩

-- §7.2, including empty X and any locally constant quota on classes.
open Tower Absorb in
theorem arbitrary_quota {X : Type} [MetricSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] {T : X → X → Prop} (t : AFTower T) (q : X → ℕ)
    (lc : ∀ x, ∀ᶠ y in 𝓝 x, q y = q x)
    (stable : ∀ x y, T x y → q y = q x) (le : ∀ x, q x ≤ (fiber T x).ncard) :
    ∃ P : Set X, IsClopen P ∧ ∀ x, qty T x P = q x := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨∅,isClopen_empty,fun x => isEmptyElim x⟩
  | inr h =>
    choose H cl cnt using fun n => select_qty t (fun j => min n j) (fun _ => min_le_right ..)
    refine ⟨{x | x ∈ H (q x)},clopen_of_near ?_,fun x => ?_⟩
    · intro x
      filter_upwards [lc x,near_mem (cl (q x)) x] with z hz e
      simpa only [mem_ofPred_eq,hz] using e
    · have eq : fiber T x ∩ {z | z ∈ H (q z)} = fiber T x ∩ H (q x) := by
        ext z
        exact and_congr_right fun h => by simp only [mem_ofPred_eq,stable x z h]
      unfold qty
      rw [eq]
      exact (cnt (q x) x).trans (min_eq_left (le x))

-- §9.2 only needs a finite cover and closedness to obtain disjoint graphs.
-- Specialize the selection to an ordered list. No Control hypothesis.
open OrbitG in
theorem make_graphs {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : X → X → Prop} (closed : IsClosed {p : X × X | R p.1 p.2}) {m : ℕ}
    (f : Fin m → X ≃ₜ X) (cover : ∀ x y, R x y → ∃ i, f i x = y) :
    Nonempty (Graphs R (Fin m)) := by
  classical
  let U (i : Fin m) := {x | R x (f i x)} ∩ ⋂ j ∈ Finset.Iio i, {x | f i x ≠ f j x}
  have first {i j x} (u : x ∈ U i) (e : f i x = f j x) : i ≤ j :=
    le_of_not_gt fun lt => mem_iInter₂.mp u.2 j (Finset.mem_Iio.mpr lt) e
  refine ⟨⟨Finset.univ,f,U,?_,fun _ _ h => h.1,?_,?_⟩⟩
  · intro i
    exact (closed.preimage (continuous_id.prodMk (f i).continuous)).measurableSet.inter
      ((Finset.Iio i).measurableSet_biInter fun j _ =>
        (isOpen_ne_fun (f i).continuous (f j).continuous).measurableSet)
  · intro i _ j _ x u v e
    exact le_antisymm (first u e) (first v e.symm)
  · intro x y r
    let S := Finset.univ.filter fun i => f i x = y
    have ex : S.Nonempty := by
      obtain ⟨i,hi⟩ := cover x y r
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    have e := (Finset.mem_filter.mp (S.min'_mem ex)).2
    refine ⟨S.min' ex,Finset.mem_univ _,⟨show R x (f (S.min' ex) x) by rwa [e],mem_iInter₂.mpr ?_⟩,e⟩
    intro j hj eq
    exact (Finset.mem_Iio.mp hj).not_ge (S.min'_le j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans e⟩))

end Paper9.Edition
