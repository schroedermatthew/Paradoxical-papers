import Paper1.Cells
import Paper1.Local
import Paper1.Separated

/-!
# Paper 1: the closed distance relation and compact partial transversals (Sections 4.1 and 5.2)
-/

namespace Paper1

open Topology

variable {V σ : Type*} [TopologicalSpace V]

/-- The empty set has a clopen matching. -/
theorem isClopenMatching_empty (L : Labels V σ) (c : V → σ) : IsClopenMatching L ∅ c :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

/-- Clopen matchings on disjoint sets combine to one on their union. -/
theorem exists_matching_iUnion {L : Labels V σ} [Nonempty σ] {κ : Type*} {Z : κ → Set V}
    {c : κ → V → σ} (hc : ∀ i, IsClopenMatching L (Z i) (c i))
    (hd : ∀ v i j, v ∈ Z i → v ∈ Z j → i = j) : ∃ c', IsClopenMatching L (⋃ i, Z i) c' := by
  classical
  let c' : V → σ := fun v => if h : ∃ i, v ∈ Z i then c h.choose v else Classical.arbitrary σ
  have hc' : ∀ i v, v ∈ Z i → c' v = c i v := by
    intro i v hi
    have h : ∃ i, v ∈ Z i := ⟨i, hi⟩
    have e : h.choose = i := hd v _ _ h.choose_spec hi
    simp only [c', dif_pos h, e]
  refine ⟨c', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    rw [hc' i v hi]
    exact (hc i).dom v hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    rw [hc' i v hi]
    exact Set.mem_iUnion.2 ⟨i, (hc i).mem v hi⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    rw [hc' i v hi, hc' i _ ((hc i).mem v hi)]
    exact (hc i).inv v hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
    filter_upwards [(hc i).loc v hi] with u hu
    exact ⟨Set.mem_iUnion.2 ⟨i, hu.1⟩, by rw [hc' i u hu.1, hc' i v hi, hu.2]⟩

/-- **Section 4.1.** The relation `d_H(x, y) ≤ s` is closed in `W × W`, where `H = G ↾ W`.
Near the first coordinate it is the union of the graphs of finitely many word maps. -/
theorem isClosed_ball_rel (L : Labels V σ) [T2Space V] {W : Set V} (hW : IsClopen W) (s : ℕ) :
    IsClosed {p : W × W | (p.2 : V) ∈ ball L.graph W {(p.1 : V)} s} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨Φ, hΦ, hΦc, hΦt⟩ := word_test L hW p.1.2 s
  have h₁ : ContinuousAt (fun q : W × W => (q.1 : V)) p :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
  have h₂ : ContinuousAt (fun q : W × W => (q.2 : V)) p :=
    (continuous_subtypeVal.comp continuous_snd).continuousAt
  have hne : ∀ᶠ q : W × W in 𝓝 p, ∀ φ ∈ Φ, φ q.1 ≠ (q.2 : V) := by
    refine hΦ.eventually_all.2 fun φ hφ => ?_
    have hc := ContinuousAt.comp (f := fun q : W × W => (q.1 : V)) (hΦc φ hφ).1 h₁
    exact (hc.ne_iff_eventually_ne h₂).1 fun h => hp ((hΦt.self_of_nhds p.2).2 ⟨φ, hφ, h⟩)
  filter_upwards [h₁.eventually hΦt, hne] with q hq hne' h
  obtain ⟨φ, hφ, heq⟩ := (hq q.2).1 h
  exact hne' φ hφ heq

/-- A compact set inside an open set lies in a clopen set inside it. -/
theorem exists_clopen_between
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {K O : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ C, IsClopen C ∧ K ⊆ C ∧ C ⊆ O := by
  refine hK.induction_on (p := fun A => ∃ C, IsClopen C ∧ A ⊆ C ∧ C ⊆ O)
    ⟨∅, isClopen_empty, Set.Subset.rfl, Set.empty_subset _⟩ ?_ ?_ ?_
  · rintro A B hAB ⟨C, h1, h2, h3⟩
    exact ⟨C, h1, hAB.trans h2, h3⟩
  · rintro A B ⟨C, h1, h2, h3⟩ ⟨D, h4, h5, h6⟩
    exact ⟨C ∪ D, h1.union h4, Set.union_subset_union h2 h5, Set.union_subset h3 h6⟩
  · intro x hx
    obtain ⟨C, hC, hxC, hCO⟩ := hbase x O hO (hKO hx)
    exact ⟨C, mem_nhdsWithin_of_mem_nhds (hC.2.mem_nhds hxC), C, hC, Set.Subset.rfl, hCO⟩

/-- **Thickening** (Section 5.2). Take finitely many compact sets such that a closed relation holds
for no pair of points from two different sets. They have clopen neighborhoods with the same
property. -/
theorem exists_clopen_separated
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {κ : Type*} [Finite κ] {D : Set (V × V)} (hD : IsClosed D) {K O : κ → Set V}
    (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i)
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ K i, ∀ b ∈ K j, (a, b) ∉ D) :
    ∃ P : κ → Set V, (∀ i, IsClopen (P i)) ∧ (∀ i, K i ⊆ P i) ∧ (∀ i, P i ⊆ O i) ∧
      ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, (a, b) ∉ D := by
  classical
  have h : ∀ i j, ∃ u v : Set V, IsOpen u ∧ IsOpen v ∧ K i ⊆ u ∧ K j ⊆ v ∧
      (i ≠ j → ∀ a ∈ u, ∀ b ∈ v, (a, b) ∉ D) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.subset_univ _, Set.subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ :=
        generalized_tube_lemma (hK i) (hK j) hD.isOpen_compl (by
          rintro ⟨a, b⟩ ⟨ha, hb⟩
          exact hsep i j hij a ha b hb)
      exact ⟨u, v, hu, hv, hKu, hKv, fun _ a ha b hb => huv (Set.mk_mem_prod ha hb)⟩
  choose u v hu hv hKu hKv huv using h
  have h2 : ∀ i, ∃ C, IsClopen C ∧ K i ⊆ C ∧ C ⊆ O i ∩ ⋂ j, (u i j ∩ v j i) := fun i =>
    exists_clopen_between hbase (hK i)
      ((hO i).inter (isOpen_iInter_of_finite fun j => (hu i j).inter (hv j i)))
      (Set.subset_inter (hKO i) (Set.subset_iInter fun j => Set.subset_inter (hKu i j) (hKv j i)))
  choose P hP hKP hPO using h2
  refine ⟨P, hP, hKP, fun i => (hPO i).trans Set.inter_subset_left, fun i j hij a ha b hb => ?_⟩
  exact huv i j hij a (Set.mem_iInter.1 (hPO i ha).2 j).1 b (Set.mem_iInter.1 (hPO j hb).2 i).2

/-- **Section 5.2.** A compact partial transversal in a clopen remainder lies in a clopen matched
set whose removal leaves a positive margin. -/
theorem compact_step (L : Labels V σ) [T2Space V] [Nonempty σ]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {K : Set V}
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hKt : ∀ x ∈ K, ∀ y ∈ K, ∀ r, y ∈ ball L.graph W {x} r → y = x) :
    ∃ (Z : Set V) (c : V → σ) (δ : ℝ), IsClopen Z ∧ Z ⊆ W ∧ K ⊆ Z ∧ IsClopenMatching L Z c ∧
      0 < δ ∧ TutteMargin L.graph (W \ Z) δ := by
  classical
  -- a neighborhood from Lemma 4.1 at each point of `K`
  have h1 : ∀ x : V, ∃ (U : Set V) (M : ℕ) (δ : ℝ), x ∈ K →
      IsClopen U ∧ x ∈ U ∧ U ⊆ W ∧ 0 < δ ∧ δ ≤ e ∧
      ∀ P, IsClopen P → P ⊆ U → ∃ Z, IsClopen Z ∧ P ⊆ Z ∧ Z ⊆ ball L.graph W P M ∧
        (∃ c, IsClopenMatching L Z c ∧ (c '' Z).Finite) ∧ TutteMargin L.graph (W \ Z) δ := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨U, hU, hxU, hUW, M, δ, hδ, hδe, h⟩ := local_removal L hbase hW he hT (hKW hx)
      exact ⟨U, M, δ, fun _ => ⟨hU, hxU, hUW, hδ, hδe, h⟩⟩
    · exact ⟨∅, 0, 0, fun h => absurd h hx⟩
  choose U M δ h1 using h1
  obtain ⟨F, hFK, hKF⟩ := hK.elim_nhds_subcover U fun x hx =>
    (h1 x hx).1.2.mem_nhds (h1 x hx).2.1
  rcases F.eq_empty_or_nonempty with rfl | hF
  · refine ⟨∅, fun _ => Classical.arbitrary σ, e, isClopen_empty, Set.empty_subset _,
      by simpa using hKF, isClopenMatching_empty L _, he, by rwa [Set.diff_empty]⟩
  -- the constants
  obtain ⟨Mm, hMm⟩ : ∃ Mm, ∀ x ∈ F, M x ≤ Mm := ⟨F.sup M, fun x hx => Finset.le_sup hx⟩
  obtain ⟨δm, hδm, hδF, hδe⟩ : ∃ δm : ℝ, 0 < δm ∧ (∀ x ∈ F, δm ≤ δ x) ∧ δm ≤ e := by
    refine ⟨F.inf' hF δ, (Finset.lt_inf'_iff hF).2 fun x hx => (h1 x (hFK x hx)).2.2.2.1,
      fun x hx => Finset.inf'_le _ hx, ?_⟩
    obtain ⟨x, hx⟩ := hF
    exact (Finset.inf'_le _ hx).trans (h1 x (hFK x hx)).2.2.2.2.1
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 6 / δm ≤ R := ⟨⌈6 / δm⌉₊, Nat.le_ceil _⟩
  -- number the neighborhoods and give each point of `K` to the first one that contains it
  let x : Fin F.card → V := fun i => (F.equivFin.symm i : V)
  have hxF : ∀ i, x i ∈ F := fun i => (F.equivFin.symm i).2
  have hx1 := fun i => h1 (x i) (hFK _ (hxF i))
  let Q : Fin F.card → Set V := fun i => U (x i) \ ⋃ j, ⋃ _ : j < i, U (x j)
  have hQ : ∀ i, IsClopen (Q i) := fun i => (hx1 i).1.diff
    (isClopen_iUnion_of_finite fun j => isClopen_iUnion_of_finite fun _ => (hx1 j).1)
  have hQd : ∀ i j, i ≠ j → ∀ v ∈ Q i, v ∉ Q j := by
    have aux : ∀ i j, i < j → ∀ v ∈ Q i, v ∉ Q j := fun i j hij v hi hj =>
      hj.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hij, hi.1⟩⟩)
    intro i j hij v hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h v hi hj
    · exact aux j i h v hj hi
  have hQK : ∀ v ∈ K, ∃ i, v ∈ Q i := by
    intro v hv
    obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.1 (hKF hv)
    have hne : {i | v ∈ U (x i)}.Nonempty := by
      refine ⟨F.equivFin ⟨y, hy⟩, ?_⟩
      change v ∈ U (F.equivFin.symm (F.equivFin ⟨y, hy⟩) : V)
      rw [Equiv.symm_apply_apply]
      exact hvy
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min _ hne
    refine ⟨i, hi, fun h => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    obtain ⟨hji, hvj⟩ := Set.mem_iUnion.1 hj
    exact hmin j hvj hji
  -- clopen neighborhoods of the pieces of `K`, far apart
  have hinc := hW.1.isClosedEmbedding_subtypeVal
  have hD := (hinc.prodMap hinc).isClosedMap _ (isClosed_ball_rel L hW (2 * Mm + 2 * R + 2))
  obtain ⟨P, hP, hKP, hPQ, hPsep⟩ := exists_clopen_separated hbase
    hD (K := fun i => K ∩ Q i) (O := Q)
    (fun i => hK.inter_right (hQ i).1) (fun i => (hQ i).2) (fun i => Set.inter_subset_right)
    (fun i j hij a ha b hb hab => by
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := hab
      change ((x : V), (y : V)) = (a, b) at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h2 := hKt x ha.1 y hb.1 (2 * Mm + 2 * R + 2) hxy
      rw [h2] at hb
      exact hQd i j hij x ha.2 hb.2)
  have hPU : ∀ i, P i ⊆ U (x i) := fun i => (hPQ i).trans Set.diff_subset
  have hPW : ∀ i, P i ⊆ W := fun i => (hPU i).trans (hx1 i).2.2.1
  choose Z hZ hPZ hZb hZc hZT using fun i => (hx1 i).2.2.2.2.2 (P i) (hP i) (hPU i)
  choose c hc _ using hZc
  have hZW : ∀ i, Z i ⊆ W := fun i => (hZb i).trans (ball_subset (hPW i) _)
  have hsep : ∀ i j, i ≠ j → ∀ a ∈ Z i, ∀ b ∈ Z j, b ∉ ball L.graph W {a} (2 * R + 2) := by
    intro i j hij a ha b hb hab
    obtain ⟨p, hp, hpa⟩ := mem_ball_iff.1 (hZb i ha)
    obtain ⟨q, hq, hqb⟩ := mem_ball_iff.1 (hZb j hb)
    have h2 := ball_add (ball_add hpa hab) (ball_symm (hPW j hq) hqb)
    have h3 := hMm _ (hxF i)
    have h4 := hMm _ (hxF j)
    have h5 : q ∈ ball L.graph W {p} (2 * Mm + 2 * R + 2) := ball_mono (by omega) h2
    exact hPsep i j hij p hp q hq ⟨(⟨p, hPW i hp⟩, ⟨q, hPW j hq⟩), h5, rfl⟩
  obtain ⟨c', hc'⟩ := exists_matching_iUnion hc fun v i j hi hj => by
    by_contra hij
    exact hsep i j hij v hi v hj (mem_ball_self _ _)
  refine ⟨⋃ i, Z i, c', δm / 2, isClopen_iUnion_of_finite hZ, Set.iUnion_subset hZW, ?_, hc',
    half_pos hδm, separated_removals hZW hδm (hT.mono hδe)
      (fun i => (hZT i).mono (hδF _ (hxF i))) hR hsep⟩
  intro v hv
  obtain ⟨i, hi⟩ := hQK v hv
  exact Set.mem_iUnion.2 ⟨i, hPZ i (hKP i ⟨hv, hi⟩)⟩

end Paper1
