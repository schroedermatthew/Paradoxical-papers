import Mathlib.Topology.ContinuousMap.Compact
import Paper3.Basic
import Paper3.ClopenCharge

/-!
# Paper 3, Appendix B.1: Clopen partitions, Cantor subclopens, and patched homeomorphisms

Provides finite clopen partition refinement (`disjointify_clopen_list`,
`exists_clopen_partition_diam_lt`), uniform clopen stability (`preimage_eq_of_dist_lt_clopen`),
Cantor inheritance on nonempty clopens (`isCantor_of_isClopen`), and gluing homeomorphisms across
matched finite clopen partitions (`patchHomeo`, `patchHomeo_preserves`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-! ### 1. Compact metric & clopen partition helpers -/

/-- Disjointify a finite list of clopen sets covering `U` into pairwise disjoint nonempty clopens
whose union is `U`, each contained in one of the original sets. -/
theorem disjointify_clopen_list {X : Type*} [TopologicalSpace X] {U : Set X}
    (L : List {S : Set X // IsClopen S}) (hsub : ∀ W ∈ L, W.1 ⊆ U)
    (hcov : U ⊆ ⋃ W ∈ L, W.1) :
    ∃ (n : ℕ) (V : Fin n → {S : Set X // IsClopen S}),
      (∀ i, (V i).1.Nonempty) ∧
      (Pairwise fun i j => Disjoint (V i).1 (V j).1) ∧
      (⋃ i, (V i).1) = U ∧
      (∀ i, ∃ W ∈ L, (V i).1 ⊆ W.1) := by
  suffices ∀ (k : ℕ) (L : List {S : Set X // IsClopen S}) (U : Set X),
      L.length = k → (∀ W ∈ L, W.1 ⊆ U) → (U ⊆ ⋃ W ∈ L, W.1) →
      ∃ (n : ℕ) (V : Fin n → {S : Set X // IsClopen S}),
        (∀ i, (V i).1.Nonempty) ∧
        (Pairwise fun i j => Disjoint (V i).1 (V j).1) ∧
        (⋃ i, (V i).1) = U ∧
        (∀ i, ∃ W ∈ L, (V i).1 ⊆ W.1) by
    exact this L.length L U rfl hsub hcov
  intro k
  induction k with
  | zero =>
    intro L U hlen _ hcov
    have hL : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hL
    have hU : U = ∅ := Set.Subset.antisymm (by simpa using hcov) (Set.empty_subset _)
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      by simp [hU], fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro L U hlen hsub hcov
    cases L with
    | nil => simp at hlen
    | cons W rest =>
    have hWsub : W.1 ⊆ U := hsub W (List.mem_cons_self ..)
    let U' : Set X := U \ W.1
    let rest' : List {S : Set X // IsClopen S} :=
      rest.map fun Z => ⟨Z.1 \ W.1, Z.2.diff W.2⟩
    have hsub' : ∀ Z ∈ rest', Z.1 ⊆ U' := by
      intro Z hZ
      obtain ⟨Z₀, hZ₀, rfl⟩ := List.mem_map.mp hZ
      exact Set.sdiff_subset_sdiff_left (hsub Z₀ (List.mem_cons_of_mem W hZ₀))
    have hcov' : U' ⊆ ⋃ Z ∈ rest', Z.1 := by
      intro x ⟨hxU, hxW⟩
      have hx := hcov hxU
      simp only [Set.mem_iUnion, List.mem_cons] at hx
      rcases hx with ⟨Z₀, rfl | hZ₀, hxZ⟩
      · exact (hxW hxZ).elim
      · exact Set.mem_iUnion₂.mpr ⟨⟨Z₀.1 \ W.1, Z₀.2.diff W.2⟩,
          List.mem_map.mpr ⟨Z₀, hZ₀, rfl⟩, ⟨hxZ, hxW⟩⟩
    obtain ⟨m, V', hne', hdisj', hcovV', hfrom'⟩ :=
      ih rest' U' (by simp [rest', Nat.succ.inj hlen]) hsub' hcov'
    by_cases hWne : W.1.Nonempty
    · refine ⟨m + 1, Fin.cons W V', ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hWne hne' i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j' =>
            have hsubU' : (V' j').1 ⊆ U' := hcovV' ▸ Set.subset_iUnion (fun k => (V' k).1) j'
            exact Set.disjoint_left.mpr fun x hxW hxV => (hsubU' hxV).2 hxW
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            have hsubU' : (V' i').1 ⊆ U' := hcovV' ▸ Set.subset_iUnion (fun k => (V' k).1) i'
            exact Set.disjoint_left.mpr fun x hxV hxW => (hsubU' hxV).2 hxW
          | succ j' =>
            exact hdisj' (fun h => hij (congrArg Fin.succ h))
      · ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.cases (fun h => hWsub h) (fun i' h => ?_) i hi
          exact (hcovV' ▸ Set.mem_iUnion.mpr ⟨i', h⟩).1
        · intro hxU
          by_cases hxW : x ∈ W.1
          · exact ⟨0, hxW⟩
          · have hxU' : x ∈ U' := ⟨hxU, hxW⟩
            rw [← hcovV', Set.mem_iUnion] at hxU'
            obtain ⟨i', hi'⟩ := hxU'
            exact ⟨i'.succ, hi'⟩
      · intro i
        refine Fin.cases ⟨W, List.mem_cons_self .., subset_rfl⟩ (fun i' => ?_) i
        obtain ⟨Z, hZ, hVZ⟩ := hfrom' i'
        obtain ⟨Z₀, hZ₀, rfl⟩ := List.mem_map.mp hZ
        exact ⟨Z₀, List.mem_cons_of_mem W hZ₀, hVZ.trans Set.sdiff_subset⟩
    · have hWemp : W.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hWne
      have hU'eq : U' = U := by simp [U', hWemp]
      refine ⟨m, V', hne', hdisj', hcovV'.trans hU'eq, fun i => ?_⟩
      obtain ⟨Z, hZ, hVZ⟩ := hfrom' i
      obtain ⟨Z₀, hZ₀, rfl⟩ := List.mem_map.mp hZ
      exact ⟨Z₀, List.mem_cons_of_mem W hZ₀, hVZ.trans Set.sdiff_subset⟩

/-- In a compact metric space with a clopen base, any clopen set `U` can be partitioned into
finitely many pairwise disjoint nonempty clopens of diameter `< ε`. -/
theorem exists_clopen_partition_diam_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    (hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    {U : Set X} (hU : IsClopen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (V : Fin n → {S : Set X // IsClopen S}),
      (∀ i, (V i).1.Nonempty) ∧
      (Pairwise fun i j => Disjoint (V i).1 (V j).1) ∧
      (⋃ i, (V i).1) = U ∧
      (∀ i, ∀ x ∈ (V i).1, ∀ y ∈ (V i).1, dist x y < ε) := by
  have hcov : ∀ x ∈ U, ∃ W : {S : Set X // IsClopen S},
      x ∈ W.1 ∧ W.1 ⊆ U ∩ Metric.ball x (ε / 2) := fun x hx => by
    have hopen : IsOpen (U ∩ Metric.ball x (ε / 2)) := hU.isOpen.inter Metric.isOpen_ball
    have hmem : x ∈ U ∩ Metric.ball x (ε / 2) := ⟨hx, Metric.mem_ball_self (half_pos hε)⟩
    obtain ⟨W, hWclop, hxW, hWsub⟩ := hBasis.exists_subset_of_mem_open hmem hopen
    exact ⟨⟨W, hWclop⟩, hxW, hWsub⟩
  obtain ⟨s, hs⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun x : U => (Classical.choose (hcov x.1 x.2)).1)
    (fun x => (Classical.choose (hcov x.1 x.2)).2.isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (Classical.choose_spec (hcov x hx)).1⟩)
  let L : List {S : Set X // IsClopen S} := s.toList.map fun x => Classical.choose (hcov x.1 x.2)
  have hLsub : ∀ W ∈ L, W.1 ⊆ U := fun W hW => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hW
    exact (Classical.choose_spec (hcov x.1 x.2)).2.trans Set.inter_subset_left
  have hLcov : U ⊆ ⋃ W ∈ L, W.1 := fun y hy => by
    have h1 := hs hy
    simp only [Set.mem_iUnion] at h1 ⊢
    rcases h1 with ⟨x, hxs, hyx⟩
    exact ⟨Classical.choose (hcov x.1 x.2),
      List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxs, rfl⟩, hyx⟩
  obtain ⟨n, V, hne, hdisj, hun, hfrom⟩ := disjointify_clopen_list L hLsub hLcov
  refine ⟨n, V, hne, hdisj, hun, fun i x hx y hy => ?_⟩
  obtain ⟨W, hWL, hVW⟩ := hfrom i
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hWL
  have hsub := (Classical.choose_spec (hcov z.1 z.2)).2
  have hxB : x ∈ Metric.ball z.1 (ε / 2) := (hsub (hVW hx)).2
  have hyB : y ∈ Metric.ball z.1 (ε / 2) := (hsub (hVW hy)).2
  calc dist x y ≤ dist x z.1 + dist z.1 y := dist_triangle x z.1 y
    _ = dist x z.1 + dist y z.1 := by rw [dist_comm z.1 y]
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hxB) (Metric.mem_ball.mp hyB)
    _ = ε := add_halves ε

/-- Two disjoint closed subsets of a compact metric space are separated by a positive distance. -/
theorem exists_pos_dist_of_disjoint_isClosed {X : Type*} [MetricSpace X] [CompactSpace X]
    {F₁ F₂ : Set X} (h₁ : IsClosed F₁) (h₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F₁, ∀ y ∈ F₂, δ ≤ dist x y := by
  by_cases hne : (F₁ ×ˢ F₂).Nonempty
  · have hcomp : IsCompact (F₁ ×ˢ F₂) := h₁.isCompact.prod h₂.isCompact
    obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne
      (continuous_dist.continuousOn)
    have hne_pt : p.1 ≠ p.2 := fun h => Set.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)
    refine ⟨dist p.1 p.2, dist_pos.mpr hne_pt, fun x hx y hy =>
      show dist p.1 p.2 ≤ dist x y from hmin (Set.mk_mem_prod hx hy)⟩
  · refine ⟨1, zero_lt_one, fun x hx y hy => (hne ⟨(x, y), hx, hy⟩).elim⟩

/-- In a compact metric space, a clopen set `U ⊆ A` has the same preimage under any two
sufficiently uniformly close continuous maps `g₁, g₂ : C(B, A)`. -/
theorem preimage_eq_of_dist_lt_clopen {A B : Type*} [MetricSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] {U : Set A} (hU : IsClopen U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g₁ g₂ : C(B, A), dist g₁ g₂ < δ → g₁ ⁻¹' U = g₂ ⁻¹' U := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_disjoint_isClosed hU.isClosed hU.isOpen.isClosed_compl
    disjoint_compl_right
  refine ⟨δ, hδ, fun g₁ g₂ hdist => ?_⟩
  ext y
  have hpt : dist (g₁ y) (g₂ y) < δ :=
    (ContinuousMap.dist_apply_le_dist y).trans_lt hdist
  constructor
  · intro h1
    by_contra h2
    have := hsep (g₁ y) h1 (g₂ y) h2
    linarith
  · intro h2
    by_contra h1
    have := hsep (g₂ y) h2 (g₁ y) h1
    rw [dist_comm] at hpt
    linarith


theorem isCantor_of_isClopen {X : Type*} [TopologicalSpace X] (hC : IsCantor X)
    {U : Set X} (hU : IsClopen U) (hUne : U.Nonempty) : IsCantor U := by
  have := hC.metrizable
  have := hC.compact
  refine
    { nonempty := ⟨⟨hUne.choose, hUne.choose_spec⟩⟩
      compact := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
      metrizable := inferInstance
      clopenBasis := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun _ h => h.isOpen)
        (fun x E hxE hEopen => by
          rw [isOpen_induced_iff] at hEopen
          rcases hEopen with ⟨W, hWopen, hWE⟩
          have hxWU : x.1 ∈ W ∩ U := ⟨by rw [← hWE] at hxE; exact hxE, x.2⟩
          obtain ⟨V, hVclop, hxV, hVsub⟩ :=
            hC.clopenBasis.exists_subset_of_mem_open hxWU (hWopen.inter hU.isOpen)
          exact ⟨Subtype.val ⁻¹' V, hVclop.preimage continuous_subtypeVal, hxV,
            fun y hy => by rw [← hWE]; exact (hVsub hy).1⟩)
      noIsolated := fun x hopen => by
        have hopenX : IsOpen (Subtype.val '' ({x} : Set U)) :=
          hU.isOpen.isOpenMap_subtypeVal _ hopen
        have hEq : Subtype.val '' ({x} : Set U) = {x.1} := Set.image_singleton
        exact hC.noIsolated x.1 (hEq ▸ hopenX) }

/-- Helper: patch homeomorphisms defined on finite clopen partitions of `A` and `B`. -/
def patchHomeo {A B ι : Type*} [TopologicalSpace A] [TopologicalSpace B] [Fintype ι]
    (cellA : ι → {S : Set A // IsClopen S}) (cellB : ι → {S : Set B // IsClopen S})
    (disjA : Pairwise fun i j => Disjoint (cellA i).1 (cellA j).1)
    (disjB : Pairwise fun i j => Disjoint (cellB i).1 (cellB j).1)
    (covA : (⋃ i, (cellA i).1) = Set.univ) (covB : (⋃ i, (cellB i).1) = Set.univ)
    (f : ∀ i : ι, (cellA i).1 ≃ₜ (cellB i).1) : A ≃ₜ B :=
  have hexA : ∀ x : A, ∃ i, x ∈ (cellA i).1 := fun x =>
    Set.mem_iUnion.mp (by rw [covA]; trivial)
  have hexB : ∀ y : B, ∃ i, y ∈ (cellB i).1 := fun y =>
    Set.mem_iUnion.mp (by rw [covB]; trivial)
  let iA (x : A) : ι := Classical.choose (hexA x)
  let iB (y : B) : ι := Classical.choose (hexB y)
  have hiA (x : A) : x ∈ (cellA (iA x)).1 := Classical.choose_spec (hexA x)
  have hiB (y : B) : y ∈ (cellB (iB y)).1 := Classical.choose_spec (hexB y)
  have huniqA : ∀ x i, x ∈ (cellA i).1 → i = iA x := fun x i hi => by
    by_contra hne; exact Set.disjoint_left.mp (disjA hne) hi (hiA x)
  have huniqB : ∀ y i, y ∈ (cellB i).1 → i = iB y := fun y i hi => by
    by_contra hne; exact Set.disjoint_left.mp (disjB hne) hi (hiB y)
  let toF (x : A) : B := (f (iA x) ⟨x, hiA x⟩).1
  let invF (y : B) : A := ((f (iB y)).symm ⟨y, hiB y⟩).1
  { toFun := toF
    invFun := invF
    left_inv := fun x => by
      have hmem : toF x ∈ (cellB (iA x)).1 := (f (iA x) ⟨x, hiA x⟩).2
      have hi : iB (toF x) = iA x := (huniqB (toF x) (iA x) hmem).symm
      have hcast : ∀ (j : ι) (hj : j = iA x) (hy : toF x ∈ (cellB j).1),
          ((f j).symm ⟨toF x, hy⟩).1 = ((f (iA x)).symm ⟨toF x, hmem⟩).1 := by
        rintro _ rfl _; rfl
      change ((f (iB (toF x))).symm ⟨toF x, hiB (toF x)⟩).1 = x
      rw [hcast (iB (toF x)) hi (hiB (toF x))]
      exact congrArg Subtype.val ((f (iA x)).left_inv ⟨x, hiA x⟩)
    right_inv := fun y => by
      have hmem : invF y ∈ (cellA (iB y)).1 := ((f (iB y)).symm ⟨y, hiB y⟩).2
      have hi : iA (invF y) = iB y := (huniqA (invF y) (iB y) hmem).symm
      have hcast : ∀ (j : ι) (hj : j = iB y) (hx : invF y ∈ (cellA j).1),
          (f j ⟨invF y, hx⟩).1 = (f (iB y) ⟨invF y, hmem⟩).1 := by
        rintro _ rfl _; rfl
      change (f (iA (invF y)) ⟨invF y, hiA (invF y)⟩).1 = y
      rw [hcast (iA (invF y)) hi (hiA (invF y))]
      exact congrArg Subtype.val ((f (iB y)).right_inv ⟨y, hiB y⟩)
    continuous_toFun := by
      rw [continuous_iff_continuousAt]
      intro x
      let i := iA x
      have hEq : toF =ᶠ[𝓝 x] fun z =>
          if h : z ∈ (cellA i).1 then (f i ⟨z, h⟩).1 else toF z := by
        filter_upwards [(cellA i).2.isOpen.mem_nhds (hiA x)] with z hz
        have hiz : iA z = i := (huniqA z i hz).symm
        simp only [hz, ↓reduceDIte, toF]
        have hcast : ∀ (j : ι) (hj : j = i) (h1 : z ∈ (cellA j).1),
            (f j ⟨z, h1⟩).1 = (f i ⟨z, hz⟩).1 := by rintro _ rfl _; rfl
        exact hcast (iA z) hiz (hiA z)
      have hcont : ContinuousAt (fun z => if h : z ∈ (cellA i).1 then (f i ⟨z, h⟩).1 else toF z) x := by
        have hsub : ContinuousOn (fun z : A => if h : z ∈ (cellA i).1 then (f i ⟨z, h⟩).1 else toF z) (cellA i).1 := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h1 : (cellA i).1.domRestrict (fun z : A => if h : z ∈ (cellA i).1 then (f i ⟨z, h⟩).1 else toF z) =
              Subtype.val ∘ (f i) := by
            funext z; simp [Set.domRestrict, z.2]
          rw [h1]
          exact continuous_subtypeVal.comp (f i).continuous
        exact hsub.continuousAt ((cellA i).2.isOpen.mem_nhds (hiA x))
      exact hcont.congr hEq.symm
    continuous_invFun := by
      rw [continuous_iff_continuousAt]
      intro y
      let i := iB y
      have hEq : invF =ᶠ[𝓝 y] fun z =>
          if h : z ∈ (cellB i).1 then ((f i).symm ⟨z, h⟩).1 else invF z := by
        filter_upwards [(cellB i).2.isOpen.mem_nhds (hiB y)] with z hz
        have hiz : iB z = i := (huniqB z i hz).symm
        simp only [hz, ↓reduceDIte, invF]
        have hcast : ∀ (j : ι) (hj : j = i) (h1 : z ∈ (cellB j).1),
            ((f j).symm ⟨z, h1⟩).1 = ((f i).symm ⟨z, hz⟩).1 := by rintro _ rfl _; rfl
        exact hcast (iB z) hiz (hiB z)
      have hcont : ContinuousAt (fun z => if h : z ∈ (cellB i).1 then ((f i).symm ⟨z, h⟩).1 else invF z) y := by
        have hsub : ContinuousOn (fun z : B => if h : z ∈ (cellB i).1 then ((f i).symm ⟨z, h⟩).1 else invF z) (cellB i).1 := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h1 : (cellB i).1.domRestrict (fun z : B => if h : z ∈ (cellB i).1 then ((f i).symm ⟨z, h⟩).1 else invF z) =
              Subtype.val ∘ (f i).symm := by
            funext z; simp [Set.domRestrict, z.2]
          rw [h1]
          exact continuous_subtypeVal.comp (f i).symm.continuous
        exact hsub.continuousAt ((cellB i).2.isOpen.mem_nhds (hiB y))
      exact hcont.congr hEq.symm }

theorem patchHomeo_apply {A B ι : Type*} [TopologicalSpace A] [TopologicalSpace B] [Fintype ι]
    (cellA : ι → {S : Set A // IsClopen S}) (cellB : ι → {S : Set B // IsClopen S})
    (disjA : Pairwise fun i j => Disjoint (cellA i).1 (cellA j).1)
    (disjB : Pairwise fun i j => Disjoint (cellB i).1 (cellB j).1)
    (covA : (⋃ i, (cellA i).1) = Set.univ) (covB : (⋃ i, (cellB i).1) = Set.univ)
    (f : ∀ i : ι, (cellA i).1 ≃ₜ (cellB i).1)
    {i : ι} {x : A} (hx : x ∈ (cellA i).1) :
    patchHomeo cellA cellB disjA disjB covA covB f x = (f i ⟨x, hx⟩).1 := by
  have hhex : ∃ j, x ∈ (cellA j).1 := Set.mem_iUnion.mp (by rw [covA]; trivial)
  have huniq : Classical.choose hhex = i := by
    by_contra hne
    exact Set.disjoint_left.mp (disjA hne) (Classical.choose_spec hhex) hx
  have hcast : ∀ (j : ι) (hj : j = i) (h1 : x ∈ (cellA j).1),
      (f j ⟨x, h1⟩).1 = (f i ⟨x, hx⟩).1 := by rintro _ rfl _; rfl
  exact hcast (Classical.choose hhex) huniq (Classical.choose_spec hhex)

theorem patchHomeo_preserves {A B ι Γ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Fintype ι] [AddCommGroup Γ]
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ}
    (cellA : ι → {S : Set A // IsClopen S}) (cellB : ι → {S : Set B // IsClopen S})
    (disjA : Pairwise fun i j => Disjoint (cellA i).1 (cellA j).1)
    (disjB : Pairwise fun i j => Disjoint (cellB i).1 (cellB j).1)
    (covA : (⋃ i, (cellA i).1) = Set.univ) (covB : (⋃ i, (cellB i).1) = Set.univ)
    (f : ∀ i : ι, (cellA i).1 ≃ₜ (cellB i).1)
    (hf : ∀ i, (μ.restrict (cellA i).1 (cellA i).2).Preserves (ν.restrict (cellB i).1 (cellB i).2) (f i)) :
    μ.Preserves ν (patchHomeo cellA cellB disjA disjB covA covB f) := by
  let F := patchHomeo cellA cellB disjA disjB covA covB f
  intro U
  have hUeq : (⋃ i ∈ (Finset.univ : Finset ι), U.1 ∩ (cellA i).1) = U.1 := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [covA]; trivial : x ∈ ⋃ i, (cellA i).1)
      exact ⟨i, hx, hi⟩⟩
  have hFUeq : (⋃ i ∈ (Finset.univ : Finset ι), F '' (U.1 ∩ (cellA i).1)) = F '' U.1 := by
    rw [← Set.image_iUnion₂, hUeq]
  have hpwA : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set _) (fun i => U.1 ∩ (cellA i).1) :=
    fun i _ j _ hne => (disjA hne).mono Set.inter_subset_right Set.inter_subset_right
  have hpwB : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set _) (fun i => F '' (U.1 ∩ (cellA i).1)) :=
    fun i _ j _ hne => Set.disjoint_image_of_injective F.injective (hpwA (Finset.mem_univ i) (Finset.mem_univ j) hne)
  have hclA : ∀ i, IsClopen (U.1 ∩ (cellA i).1) := fun i => U.2.inter (cellA i).2
  have hclB : ∀ i, IsClopen (F '' (U.1 ∩ (cellA i).1)) := fun i =>
    ⟨F.isClosedMap _ (hclA i).isClosed, F.isOpenMap _ (hclA i).isOpen⟩
  have hsumA := μ.sum_biUnion Finset.univ (fun i => ⟨U.1 ∩ (cellA i).1, hclA i⟩) hpwA
  have hsumB := ν.sum_biUnion Finset.univ (fun i => ⟨F '' (U.1 ∩ (cellA i).1), hclB i⟩) hpwB
  rw [μ.val_eq_of_eq _ U.2 hUeq] at hsumA
  rw [ν.val_eq_of_eq _ ⟨F.isClosedMap _ U.2.isClosed, F.isOpenMap _ U.2.isOpen⟩ hFUeq] at hsumB
  rw [hsumA, hsumB]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Ui : {S : Set (cellA i).1 // IsClopen S} := ⟨Subtype.val ⁻¹' U.1, U.2.preimage continuous_subtypeVal⟩
  have hpre : Subtype.val '' Ui.1 = U.1 ∩ (cellA i).1 := by
    ext x; simp [Ui, and_comm]
  have himg : Subtype.val '' ((f i) '' Ui.1) = F '' (U.1 ∩ (cellA i).1) := by
    ext y; simp only [Set.mem_image, Ui, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, ⟨⟨x, hxA⟩, hxU, rfl⟩, rfl⟩
      exact ⟨x, ⟨hxU, hxA⟩, patchHomeo_apply cellA cellB disjA disjB covA covB f hxA⟩
    · rintro ⟨x, ⟨hxU, hxA⟩, rfl⟩
      exact ⟨f i ⟨x, hxA⟩, ⟨⟨x, hxA⟩, hxU, rfl⟩,
        (patchHomeo_apply cellA cellB disjA disjB covA covB f hxA).symm⟩
  have hfi := hf i Ui
  change ν.val ⟨Subtype.val '' ((f i) '' Ui.1), _⟩ = μ.val ⟨Subtype.val '' Ui.1, _⟩ at hfi
  exact (ν.val_eq_of_eq _ _ himg).symm.trans (hfi.trans (μ.val_eq_of_eq _ _ hpre))


end BaireCompletion
end Paper3
