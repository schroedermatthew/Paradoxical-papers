import Paper3.AssemblyIntegral

/-!
# Paper 3, §7.3: Positivity of invariant probabilities on minimal compact `ColorGraph`s

Proves `invariantProb_pos_of_minimal` and exports the generic assembly toolkit
(`AssemblyAdd`, `AssemblyPieces`, `AssemblyIntegral`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Assembly

/-! ### 5. §7.3 Positivity of any invariant probability on a minimal compact `ColorGraph` -/

/-- Apply a finite list of colors `w` left-to-right to a vertex `x` in a `ColorGraph`. -/
def colorWalkEnd {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I) : List I → V → V
  | [], x => x
  | c :: rest, x => colorWalkEnd G rest (G.turn c x)

/-- Predicate: every step of `w` starting at `x` is active in `G`. -/
def colorWalkValid {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I) : List I → V → Prop
  | [], _ => True
  | c :: rest, x => x ∈ G.active c ∧ colorWalkValid G rest (G.turn c x)

theorem isClopen_colorWalk_preimage {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I)
    (w : List I) {U : Set V} (hU : IsClopen U) :
    IsClopen {x : V | colorWalkValid G w x ∧ colorWalkEnd G w x ∈ U} := by
  induction w with
  | nil => simpa [colorWalkValid, colorWalkEnd] using hU
  | cons c rest ih =>
    have hEq : {x : V | colorWalkValid G (c :: rest) x ∧ colorWalkEnd G (c :: rest) x ∈ U} =
        G.active c ∩ (G.turn c ⁻¹' {y : V | colorWalkValid G rest y ∧ colorWalkEnd G rest y ∈ U}) := by
      ext x
      simp only [Set.mem_ofPred_eq, colorWalkValid, colorWalkEnd, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [hEq]
    exact (G.active_clopen c).inter (ih.preimage (G.turn c).continuous)

theorem invariantProb_colorWalk_le {V I : Type*} [TopologicalSpace V] {G : ColorGraph V I}
    (ν : G.InvariantProb) (w : List I) {U : Set V} (hU : IsClopen U) :
    ν.val {x : V | colorWalkValid G w x ∧ colorWalkEnd G w x ∈ U} ≤ ν.val U := by
  induction w with
  | nil => simp [colorWalkValid, colorWalkEnd]
  | cons c rest ih =>
    let W := {x : V | colorWalkValid G (c :: rest) x ∧ colorWalkEnd G (c :: rest) x ∈ U}
    let W' := {y : V | colorWalkValid G rest y ∧ colorWalkEnd G rest y ∈ U}
    have hWcl : IsClopen W := isClopen_colorWalk_preimage G (c :: rest) hU
    have hW'cl : IsClopen W' := isClopen_colorWalk_preimage G rest hU
    have hWsub : W ⊆ G.active c := fun _ hx => hx.1.1
    have himg_sub : G.turn c '' W ⊆ W' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx.1.2, hx.2⟩
    have himg_cl : IsClopen (G.turn c '' W) :=
      ⟨(G.turn c).isClosedMap _ hWcl.isClosed, (G.turn c).isOpenMap _ hWcl.isOpen⟩
    calc ν.val W = ν.val (G.turn c '' W) := (ν.inv_active c hWcl hWsub).symm
      _ ≤ ν.val W' := ν.val_mono himg_cl hW'cl himg_sub
      _ ≤ ν.val U := ih

theorem exists_colorWalk_of_reachable {V I : Type*} [TopologicalSpace V] {G : ColorGraph V I}
    {x y : V} (h : G.toSimpleGraph.Reachable x y) :
    ∃ w : List I, colorWalkValid G w x ∧ colorWalkEnd G w x = y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨[], trivial, rfl⟩
  | @cons u v z huv q ih =>
    obtain ⟨c, hc, hturn⟩ := huv
    obtain ⟨w, hval, hend⟩ := ih
    exact ⟨c :: w, ⟨hc, hturn.symm ▸ hval⟩, by simp [colorWalkEnd, hturn, hend]⟩

/-- **§7.3**: On a compact minimal `ColorGraph`, every invariant probability assigns strictly
positive mass to every nonempty clopen set! -/
theorem invariantProb_pos_of_minimal {V I : Type*} [TopologicalSpace V] [CompactSpace V]
    {G : ColorGraph V I} (hMin : G.Minimal) (ν : G.InvariantProb)
    {U : Set V} (hU : IsClopen U) (hUne : U.Nonempty) : 0 < ν.val U := by
  have hcov : ∀ x : V, ∃ w : List I, colorWalkValid G w x ∧ colorWalkEnd G w x ∈ U := fun x => by
    obtain ⟨y, hyU, hyR⟩ := (dense_iff_inter_open.mp (hMin x)) U hU.isOpen hUne
    obtain ⟨w, hval, hend⟩ := exists_colorWalk_of_reachable hyR
    exact ⟨w, hval, hend.symm ▸ hyU⟩
  let W (x : V) : Set V :=
    {z : V | colorWalkValid G (Classical.choose (hcov x)) z ∧
      colorWalkEnd G (Classical.choose (hcov x)) z ∈ U}
  have hWcl : ∀ x, IsClopen (W x) := fun x => isClopen_colorWalk_preimage G _ hU
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W (fun x => (hWcl x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Classical.choose_spec (hcov x)⟩)
  -- Subadditivity of `ν` over `s`: `ν(⋃ x ∈ s, W x) ≤ ∑ x ∈ s, ν(W x)`!
  have hsubadd : ∀ (t : Finset V),
      ν.val (⋃ x ∈ t, W x) ≤ ∑ x ∈ t, ν.val (W x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [ν.val_empty]
    | @insert a t ha ih =>
      have hU_t : IsClopen (⋃ x ∈ t, W x) := isClopen_biUnion_finset fun x _ => hWcl x
      have hdiff_cl : IsClopen (W a \ ⋃ x ∈ t, W x) := (hWcl a).diff hU_t
      have hun : (⋃ x ∈ insert a t, W x) = (W a \ ⋃ x ∈ t, W x) ∪ (⋃ x ∈ t, W x) := by
        ext z
        by_cases hz : z ∈ ⋃ x ∈ t, W x
        · simp [hz]
        · simp [hz]
      rw [hun, ν.add_disjoint _ _ hdiff_cl hU_t disjoint_sdiff_self_left, Finset.sum_insert ha]
      have hle : ν.val (W a \ ⋃ x ∈ t, W x) ≤ ν.val (W a) :=
        ν.val_mono hdiff_cl (hWcl a) Set.sdiff_subset
      linarith
  have h1 : (1 : ℝ) ≤ ∑ x ∈ s, ν.val (W x) := by
    have huniv : (⋃ x ∈ s, W x) = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _) (fun z _ => hs (Set.mem_univ z))
    calc (1 : ℝ) = ν.val Set.univ := ν.univ_one.symm
      _ = ν.val (⋃ x ∈ s, W x) := by rw [huniv]
      _ ≤ ∑ x ∈ s, ν.val (W x) := hsubadd s
  have h2 : ∑ x ∈ s, ν.val (W x) ≤ (s.card : ℝ) * ν.val U := by
    calc ∑ x ∈ s, ν.val (W x)
        ≤ ∑ _x ∈ s, ν.val U := Finset.sum_le_sum fun x _ => invariantProb_colorWalk_le ν _ hU
      _ = (s.card : ℝ) * ν.val U := by simp [Finset.sum_const, nsmul_eq_mul]
  by_contra hle
  push Not at hle
  have h0 : ν.val U = 0 := le_antisymm hle (ν.nonneg U hU)
  rw [h0, mul_zero] at h2
  linarith

end Assembly
end Paper3
