import Paper3.InvProbUnion

/-!
# Paper 3, §9.2: Full-support invariant probability forces `C = C₀ = C₁`

Follows `PAPER.md` §9.2 directly:
1. Summing the equal masses of each color domain and range counts each side `d` times, so
   `ν(V₀) = ν(V₁)` (`invariantProb_side_eq`).
2. Given any clopen one-sided matching `M` on `k` copies covering side `s`, each finitely many
   clopen piece `D_{r, i, r'}` has the same mass as its matched target image `R_{r, i, r'}`, so
   the clopen unused target set `U_{r'}` has mass zero and hence is empty by full support
   (`isPerfect_of_coversSide_of_fullSupport`).
3. Consequently `C(G) = C₀(G) = C₁(G)` (`clopenSide_eq_clopenPerfect_of_fullSupport`).
4. On a minimal graph every invariant probability has full support by §7.3, so the same holds
   (`clopenSide_eq_clopenPerfect_of_minimal`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace InvariantProb

/-- **§9.2 (side balance)**: On a `d`-regular (`d > 0`) bipartite graph, any invariant
probability `ν` on clopens gives equal mass to the two sides (`ν(V₀) = ν(V₁)`). -/
theorem invariantProb_side_eq {V I : Type*} [TopologicalSpace V] [Fintype I]
    {G : ColorGraph V I} {d : ℕ} (hreg : G.Regular d) (hdpos : 0 < d)
    (ν : G.InvariantProb) :
    ν.val (G.sideSet false) = ν.val (G.sideSet true) := by
  -- For each side `s`, partition `V_s` by the active-color set `A(x) ⊆ I` (always of size `d`).
  let actSet (x : V) : Finset I := Finset.univ.filter fun i => x ∈ G.active i
  have hact_lc : IsLocallyConstant actSet := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hall : ∀ᶠ y in nhds x, ∀ i : I, (y ∈ G.active i ↔ x ∈ G.active i) :=
      eventually_all.mpr fun i => by
        by_cases hx : x ∈ G.active i
        · filter_upwards [(G.active_clopen i).isOpen.mem_nhds hx] with y hy
          exact ⟨fun _ => hx, fun _ => hy⟩
        · filter_upwards [(G.active_clopen i).compl.isOpen.mem_nhds hx] with y hy
          exact ⟨fun h => (hy h).elim, fun h => (hx h).elim⟩
    filter_upwards [hall] with y hy
    ext i; simp [actSet, hy i]
  have hcount : ∀ s : Bool,
      ∑ i : I, ν.val (G.active i ∩ G.sideSet s) = (d : ℝ) * ν.val (G.sideSet s) := fun s => by
    let P (S : Finset I) : Set V := G.sideSet s ∩ actSet ⁻¹' {S}
    have hP_cl : ∀ S : Finset I, IsClopen (P S) := fun S =>
      (G.isClopen_sideSet s).inter (hact_lc.isClopen_fiber S)
    have hP_disj : ((Finset.univ : Finset (Finset I)) : Set (Finset I)).PairwiseDisjoint P :=
      fun S₁ _ S₂ _ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2)
    have hside_un : (⋃ S ∈ (Finset.univ : Finset (Finset I)), P S) = G.sideSet s := by
      ext x; simp [P]
    have hact_un : ∀ i : I,
        (⋃ S ∈ (Finset.univ.filter fun S : Finset I => i ∈ S), P S) =
          G.active i ∩ G.sideSet s := fun i => by
      ext x
      simp only [P, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, hiS, hxs, hax⟩
        rw [← hax] at hiS
        exact ⟨(Finset.mem_filter.mp hiS).2, hxs⟩
      · rintro ⟨hxi, hxs⟩
        exact ⟨actSet x, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩, hxs, rfl⟩
    have hLHS : ∑ i : I, ν.val (G.active i ∩ G.sideSet s) =
        ∑ S : Finset I, (S.card : ℝ) * ν.val (P S) := by
      calc ∑ i : I, ν.val (G.active i ∩ G.sideSet s)
          = ∑ i : I, ∑ S ∈ Finset.univ.filter (fun S : Finset I => i ∈ S), ν.val (P S) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← hact_un i]
              exact ν.sum_biUnion _ P (fun S _ => hP_cl S)
                (hP_disj.subset (by simp))
        _ = ∑ i : I, ∑ S : Finset I, if i ∈ S then ν.val (P S) else 0 := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        _ = ∑ S : Finset I, ∑ i : I, if i ∈ S then ν.val (P S) else 0 := Finset.sum_comm
        _ = ∑ S : Finset I, (S.card : ℝ) * ν.val (P S) := by
              refine Finset.sum_congr rfl fun S _ => by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul]
    rw [hLHS, ← hside_un, ν.sum_biUnion _ P (fun S _ => hP_cl S) hP_disj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hcard : S.card = d
    · rw [hcard]
    · have hemp : P S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hax⟩ =>
        hcard ((congrArg Finset.card hax.symm).trans (hreg x))
      rw [hemp, ν.val_empty, mul_zero, mul_zero]
  have hmatch : ∀ i : I,
      ν.val (G.active i ∩ G.sideSet false) = ν.val (G.active i ∩ G.sideSet true) := fun i => by
    have himg : G.turn i '' (G.active i ∩ G.sideSet false) = G.active i ∩ G.sideSet true := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, ⟨hact, hx0⟩, rfl⟩
        exact ⟨G.stays i x hact, by change G.side (G.turn i x) = true; rw [G.changes i x hact, show G.side x = false from hx0]; rfl⟩
      · rintro ⟨hact, hy1⟩
        exact ⟨G.turn i y, ⟨G.stays i y hact, by change G.side (G.turn i y) = false; rw [G.changes i y hact, show G.side y = true from hy1]; rfl⟩, G.invol i y⟩
    rw [← himg]
    exact (ν.inv i _ ((G.active_clopen i).inter (G.isClopen_sideSet false)) Set.Subset.rfl).symm
  have heq : (d : ℝ) * ν.val (G.sideSet false) = (d : ℝ) * ν.val (G.sideSet true) := by
    rw [← hcount false, ← hcount true]
    exact Finset.sum_congr rfl fun i _ => hmatch i
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)) heq

/-- **§9.2 (clopen injection argument)**: On a `d`-regular (`d > 0`) bipartite graph with a
full-support invariant probability on clopens, every clopen matching covering side `s` leaves
no unused target vertices on `!s`, and is therefore already a perfect matching. -/
theorem isPerfect_of_coversSide_of_fullSupport {V I : Type*} [TopologicalSpace V] [Fintype I]
    {G : ColorGraph V I} {d : ℕ} (hreg : G.Regular d) (hdpos : 0 < d)
    (hfull : G.HasFullSupportInvariantProb) {s : Bool} {k : ℕ}
    {M : ColorGraph.Inst V I k} (hcov : G.CoversSide s k M) (hlc : IsLocallyConstant M) :
    G.IsPerfect k M := by
  obtain ⟨ν, hpos⟩ := hfull
  have hsides : ν.val (G.sideSet s) = ν.val (G.sideSet (!s)) := by
    cases s
    · exact invariantProb_side_eq hreg hdpos ν
    · exact (invariantProb_side_eq hreg hdpos ν).symm
  -- Clopen pieces `D r (i, r') = {x ∈ V_s | M x r = some (i, r')}` and their matched images
  -- `R r' (i, r) = {y ∈ V_{!s} | M y r' = some (i, r)}`, plus unused target `U r' = {y ∈ V_{!s} | M y r' = none}`.
  let D (r : Fin k) (p : I × Fin k) : Set V := G.sideSet s ∩ {x | M x r = some p}
  let R (r' : Fin k) (p : I × Fin k) : Set V := G.sideSet (!s) ∩ {y | M y r' = some p}
  let U (r' : Fin k) : Set V := G.sideSet (!s) ∩ {y | M y r' = none}
  have hD_cl : ∀ r p, IsClopen (D r p) := fun r p =>
    (G.isClopen_sideSet s).inter ((hlc.comp (fun f => f r)).isClopen_fiber (some p))
  have hR_cl : ∀ r' p, IsClopen (R r' p) := fun r' p =>
    (G.isClopen_sideSet (!s)).inter ((hlc.comp (fun f => f r')).isClopen_fiber (some p))
  have hU_cl : ∀ r', IsClopen (U r') := fun r' =>
    (G.isClopen_sideSet (!s)).inter ((hlc.comp (fun f => f r')).isClopen_fiber none)
  -- Each piece `D r (i, r')` maps bijectively by `G.turn i` onto `R r' (i, r)`, preserving `ν`.
  have hDR_mass : ∀ (r r' : Fin k) (i : I), ν.val (D r (i, r')) = ν.val (R r' (i, r)) := fun r r' i => by
    have himg : G.turn i '' D r (i, r') = R r' (i, r) := by
      ext y; simp only [Set.mem_image, D, R, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hxs, hmx⟩, rfl⟩
        obtain ⟨hact, hback⟩ := hcov.1 x r i r' hmx
        refine ⟨?_, hback⟩
        change G.side (G.turn i x) = !s
        rw [G.changes i x hact, show G.side x = s from hxs]
      · rintro ⟨hys, hmy⟩
        obtain ⟨hact, hback⟩ := hcov.1 y r' i r hmy
        refine ⟨G.turn i y, ⟨?_, hback⟩, G.invol i y⟩
        change G.side (G.turn i y) = s
        rw [G.changes i y hact, show G.side y = !s from hys, Bool.not_not]
    cases s with
    | false =>
      have hsub : D r (i, r') ⊆ G.active i ∩ G.sideSet false := fun x ⟨hxs, hmx⟩ =>
        ⟨(hcov.1 x r i r' hmx).1, hxs⟩
      rw [← himg]
      exact (ν.inv i _ (hD_cl r (i, r')) hsub).symm
    | true =>
      have hsub : R r' (i, r) ⊆ G.active i ∩ G.sideSet false := fun y ⟨hys, hmy⟩ =>
        ⟨(hcov.1 y r' i r hmy).1, hys⟩
      have himg' : G.turn i '' R r' (i, r) = D r (i, r') := by
        rw [← himg, ← Set.image_comp]
        have hid : (G.turn i ∘ G.turn i) = id := funext (G.invol i)
        rw [hid, Set.image_id]
      rw [← himg']
      exact ν.inv i _ (hR_cl r' (i, r)) hsub
  -- Summing `D r (i, r')` over `(i, r')` recovers `ν(V_s)`.
  have hsumD : ∀ r : Fin k, ∑ p : I × Fin k, ν.val (D r p) = ν.val (G.sideSet s) := fun r => by
    have hun : (⋃ p ∈ (Finset.univ : Finset (I × Fin k)), D r p) = G.sideSet s := by
      ext x; simp only [D, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hxs, _⟩; exact hxs
      · intro hxs
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hcov.2 x r hxs)
        exact ⟨p, trivial, hxs, hp⟩
    rw [← hun]
    exact (ν.sum_biUnion Finset.univ (D r) (fun p _ => hD_cl r p)
      (fun p₁ _ p₂ _ hne => Set.disjoint_left.mpr fun x h1 h2 =>
        hne (Option.some.inj (h1.2.symm.trans h2.2)))).symm
  -- On target copy `r'`, `U r'` and `{R r' (i, r)}` partition `V_{!s}`.
  have hsumR : ∀ r' : Fin k,
      ν.val (U r') + ∑ p : I × Fin k, ν.val (R r' p) = ν.val (G.sideSet (!s)) := fun r' => by
    have hR_un_cl : IsClopen (⋃ p ∈ (Finset.univ : Finset (I × Fin k)), R r' p) := by
      have : (⋃ p ∈ (Finset.univ : Finset (I × Fin k)), R r' p) = G.sideSet (!s) \ U r' := by
        ext y; simp only [R, U, Set.mem_iUnion, Finset.mem_univ, Set.mem_sdiff,
          Set.mem_inter_iff, Set.mem_ofPred_eq, not_and]
        cases h : M y r' with
        | none => simp
        | some p => simp
      rw [this]; exact (G.isClopen_sideSet (!s)).diff (hU_cl r')
    have hun_all : U r' ∪ (⋃ p ∈ (Finset.univ : Finset (I × Fin k)), R r' p) = G.sideSet (!s) := by
      ext y; simp only [U, R, Set.mem_union, Set.mem_iUnion, Finset.mem_univ,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases h : M y r' with
      | none => simp
      | some p => simp
    have hdisj : Disjoint (U r') (⋃ p ∈ (Finset.univ : Finset (I × Fin k)), R r' p) :=
      Set.disjoint_left.mpr fun y hU hR => by
        rcases Set.mem_iUnion₂.mp hR with ⟨p, _, _, hmp⟩
        have : (none : Option (I × Fin k)) = some p := hU.2.symm.trans hmp
        cases this
    rw [← hun_all, ν.add_disjoint _ _ (hU_cl r') hR_un_cl hdisj,
      ν.sum_biUnion Finset.univ (R r') (fun p _ => hR_cl r' p)
        (fun p₁ _ p₂ _ hne => Set.disjoint_left.mpr fun y h1 h2 =>
          hne (Option.some.inj (h1.2.symm.trans h2.2)))]
  -- Sum over all copies `r, r' : Fin k`: total mass of `U r'` is 0!
  have hsum_DR : ∑ r' : Fin k, ∑ p : I × Fin k, ν.val (R r' p) =
      ∑ r : Fin k, ∑ p : I × Fin k, ν.val (D r p) := by
    simp_rw [Fintype.sum_prod_type]
    calc ∑ r' : Fin k, ∑ i : I, ∑ r : Fin k, ν.val (R r' (i, r))
        = ∑ i : I, ∑ r' : Fin k, ∑ r : Fin k, ν.val (R r' (i, r)) := Finset.sum_comm
      _ = ∑ i : I, ∑ r : Fin k, ∑ r' : Fin k, ν.val (R r' (i, r)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : I, ∑ r' : Fin k, ν.val (R r' (i, r)) := Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : I, ∑ r' : Fin k, ν.val (D r (i, r')) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun r' _ => (hDR_mass r r' i).symm
  have hU_sum_zero : ∑ r' : Fin k, ν.val (U r') = 0 := by
    have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun r' _ => hsumR r'
    rw [Finset.sum_add_distrib, hsum_DR] at htot
    simp_rw [hsumD, hsides] at htot
    linarith
  have hU_empty : ∀ r' : Fin k, U r' = ∅ := fun r' => by
    by_contra hne
    have hne' : (U r').Nonempty := Set.ne_empty_iff_nonempty.mp hne
    have hpos_r : 0 < ν.val (U r') := hpos _ (hU_cl r') hne'
    have hle : ν.val (U r') ≤ ∑ j : Fin k, ν.val (U j) :=
      Finset.single_le_sum (fun j _ => ν.nonneg _ (hU_cl j)) (Finset.mem_univ r')
    linarith
  refine ⟨hcov.1, fun x r => ?_⟩
  by_cases hxs : G.side x = s
  · exact hcov.2 x r hxs
  · have hxs' : x ∈ G.sideSet (!s) := by
      change G.side x = !s
      cases hs : G.side x <;> cases s <;> simp_all
    cases hm : M x r with
    | some _ => rfl
    | none =>
      have : x ∈ U r := ⟨hxs', hm⟩
      rw [hU_empty r] at this
      exact this.elim

/-- **§9.2 (first paragraph)**: If `G` is `d`-regular (`d > 0`) and carries a full-support
invariant probability on clopens, then `C(G) = C₀(G) = C₁(G)`! -/
theorem clopenSide_eq_clopenPerfect_of_fullSupport {V I : Type*} [TopologicalSpace V] [Fintype I]
    {G : ColorGraph V I} {d : ℕ} (hreg : G.Regular d) (hdpos : 0 < d)
    (hfull : G.HasFullSupportInvariantProb) :
    G.clopenPerfect = G.clopenSide false ∧ G.clopenPerfect = G.clopenSide true := by
  have hone : ∀ s : Bool, G.clopenSide s ⊆ G.clopenPerfect := fun s k ⟨M, hcov, hlc⟩ =>
    ⟨M, isPerfect_of_coversSide_of_fullSupport hreg hdpos hfull hcov hlc, hlc⟩
  exact ⟨Set.Subset.antisymm (G.clopenPerfect_subset_clopenSide false) (hone false),
         Set.Subset.antisymm (G.clopenPerfect_subset_clopenSide true) (hone true)⟩

/-- **§9.2 with §7.3**: On a minimal compact graph every invariant probability has full support. -/
theorem hasFullSupportInvariantProb_of_minimal {V I : Type*} [TopologicalSpace V] [CompactSpace V]
    {G : ColorGraph V I} (hmin : G.Minimal) (hp : G.HasInvariantProb) :
    G.HasFullSupportInvariantProb :=
  let ⟨ν⟩ := hp
  ⟨ν, fun _ hU hne => Assembly.invariantProb_pos_of_minimal hmin ν hU hne⟩

/-- **§9.2 (minimal graphs)**: If a minimal `d`-regular (`d > 0`) compact graph has an invariant
probability on clopens, then `C(G) = C₀(G) = C₁(G)`. -/
theorem clopenSide_eq_clopenPerfect_of_minimal {V I : Type*} [TopologicalSpace V] [CompactSpace V]
    [Fintype I] {G : ColorGraph V I} {d : ℕ} (hreg : G.Regular d) (hdpos : 0 < d)
    (hmin : G.Minimal) (hp : G.HasInvariantProb) :
    G.clopenPerfect = G.clopenSide false ∧ G.clopenPerfect = G.clopenSide true :=
  clopenSide_eq_clopenPerfect_of_fullSupport hreg hdpos
    (hasFullSupportInvariantProb_of_minimal hmin hp)

end InvariantProb
end Paper3
