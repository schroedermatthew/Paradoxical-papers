import Paper10.CliqueTutte
import Mathlib.Data.Finset.SymmDiff

/-!
# Paper 10: equality in the strict Tutte condition for the graph with cliques (proof of Proposition 13)

We orient the base edges by a Borel order and reverse a Borel set of edges, so that all outdegrees become even at almost every vertex
(`exists_even_orientation`). Then we delete the outgoing port of every base edge. No external edge survives, and in every clique an odd number
of points is left. The deleted set has at most the measure `2 / 5`, and there is one odd component in almost every clique. So condition (2)
does not hold with a constant that is smaller than `1 / 2` (`half_le_of_clique`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {φ : X → ℝ}

/-- **Labels in Borel order.** The neighbors of every vertex can be labeled by `0, …, d - 1` in the order of the values of `φ`. -/
theorem exists_labeling [MeasurableEq X] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ x, (G.neighborSet x).ncard = d) :
    ∃ ℓ : X → X → Fin d, IsLabeling G ℓ ∧ ∀ x y z, G.Adj x y → G.Adj x z → (φ y < φ z ↔ ℓ x y < ℓ x z) := by
  classical
  -- the number of smaller neighbors
  let r : X → X → ℕ := fun x y => {z | G.Adj x z ∧ φ z < φ y}.ncard
  have hfin : ∀ x y, {z | G.Adj x z ∧ φ z < φ y}.Finite := fun x y => (hG.finite x).subset fun z hz => hz.1
  have hlt : ∀ x y z, G.Adj x y → φ y < φ z → r x y < r x z := fun x y z e h => by
    refine ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.trans h⟩, fun h' => ?_⟩ (hfin x z)
    exact lt_irrefl _ (h' (show y ∈ {w | G.Adj x w ∧ φ w < φ z} from ⟨e, h⟩)).2
  have hrd : ∀ x y, G.Adj x y → r x y < d := fun x y e => by
    rw [← hreg x]
    refine ncard_lt_ncard ⟨fun w hw => hw.1, fun h' => ?_⟩ (hG.finite x)
    exact lt_irrefl _ (h' (show y ∈ G.neighborSet x from e)).2
  have hrm : Measurable fun q : X × X => r q.1 q.2 := by
    have h1 := R.measurable_encard (g := fun q : X × X => q.1) (S := fun q z => G.Adj q.1 z ∧ φ z < φ q.2) measurable_fst
      ((hG.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).and
        (measurableSet_lt (hφm.comp measurable_snd) (hφm.comp (measurable_snd.comp measurable_fst))).mem) fun q z h => hG.rel h.1
    refine measurable_to_countable' fun n => ?_
    have h2 : (fun q : X × X => r q.1 q.2) ⁻¹' {n} = {q | ({z | G.Adj q.1 z ∧ φ z < φ q.2}.encard : ℝ≥0∞) = n} := by
      ext q
      rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, ← (hfin q.1 q.2).cast_ncard_eq]
      exact ⟨fun h => by rw [show {z | G.Adj q.1 z ∧ φ z < φ q.2}.ncard = n from h]; rfl, fun h => by exact_mod_cast h⟩
    rw [h2]; exact (h1.eq_const _).setOf
  refine ⟨fun x y => ⟨r x y % d, Nat.mod_lt _ hd⟩, ⟨?_, fun x => ?_⟩, fun x y z hy hz => ?_⟩
  · exact (Measurable.of_discrete (f := fun n : ℕ => (⟨n % d, Nat.mod_lt _ hd⟩ : Fin d))).comp hrm
  · have hinj : InjOn (fun y => (⟨r x y % d, Nat.mod_lt _ hd⟩ : Fin d)) (G.neighborSet x) := by
      intro y hy z hz h
      have h1 : r x y = r x z := by
        have h2 := congrArg Fin.val h
        simp only [Nat.mod_eq_of_lt (hrd x y hy), Nat.mod_eq_of_lt (hrd x z hz)] at h2; exact h2
      by_contra hne
      rcases lt_or_gt_of_ne (hφ.ne hne) with h2 | h2
      · exact absurd h1 (hlt x y z hy h2).ne
      · exact absurd h1 (hlt x z y hz h2).ne'
    refine ⟨mapsTo_univ _ _, hinj, ?_⟩
    -- an injective map between finite sets of the same size is surjective
    have h1 := hinj.ncard_image
    rw [hreg x] at h1
    have h2 : (fun y => (⟨r x y % d, Nat.mod_lt _ hd⟩ : Fin d)) '' G.neighborSet x = univ :=
      eq_of_subset_of_ncard_le (subset_univ _) (by rw [h1, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]) (toFinite _)
    exact h2.ge
  · rw [Fin.lt_def]
    simp only [Nat.mod_eq_of_lt (hrd x y hy), Nat.mod_eq_of_lt (hrd x z hz)]
    refine ⟨hlt x y z hy, fun h => ?_⟩
    rcases lt_trichotomy (φ y) (φ z) with h1 | h1 | h1
    · exact h1
    · rw [hφ h1] at h; exact absurd h (lt_irrefl _)
    · exact absurd (hlt x z y hz h1) (lt_asymm h)

/-- **Even outdegrees.** In a four-regular forest there is a Borel orientation of the edges for which almost all outdegrees are even. The
exceptional set is a union of components. -/
theorem exists_even_orientation [MeasurableEq X] [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ)
    (hac : G.IsAcyclic) (hreg : ∀ x, (G.neighborSet x).ncard = 4) :
    ∃ Z, ∃ D : X → X → Prop, MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, R.r x y → x ∈ Z → y ∈ Z) ∧ (Measurable fun q : X × X => D q.1 q.2) ∧
      (∀ x y, D x y → G.Adj x y) ∧ (∀ x y, G.Adj x y → (D x y ↔ ¬D y x)) ∧ ∀ x ∉ Z, Even {y | D x y}.ncard := by
  classical
  obtain ⟨Z, hZ, hZ0, hZs, hsel⟩ := exists_selection hG hφ hφm hac hreg
  -- the orientation by the Borel order
  let O : X → X → Prop := fun x y => G.Adj x y ∧ φ x < φ y
  have hOm : Measurable fun q : X × X => O q.1 q.2 :=
    hG.measurable.and (measurableSet_lt (hφm.comp measurable_fst) (hφm.comp measurable_snd)).mem
  have hOf : ∀ x, {y | O x y}.Finite := fun x => (hG.finite x).subset fun y h => h.1
  have hB : MeasurableSet {x | Odd {y | O x y}.ncard} := by
    have h1 := R.measurable_encard (g := fun x : X => x) (S := O) measurable_id hOm fun x y h => hG.rel h.1
    have h2 : {x | Odd {y | O x y}.ncard} = {x | ∃ n : ℕ, Odd n ∧ ({y | O x y}.encard : ℝ≥0∞) = n} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, ← (hOf x).cast_ncard_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨n, hn, h⟩ => by
        have h3 : {y | O x y}.ncard = n := by exact_mod_cast h
        exact h3 ▸ hn⟩
    rw [h2]
    exact (Measurable.exists fun n => measurable_const.and (h1.eq_const _)).setOf
  obtain ⟨S, hSm, hSs, hSa, hSp⟩ := hsel _ hB
  refine ⟨Z, fun x y => G.Adj x y ∧ ¬(φ x < φ y ↔ S x y), hZ, hZ0, hZs, ?_, fun x y h => h.1, fun x y e => ?_, fun x hx => ?_⟩
  · exact hG.measurable.and ((measurableSet_lt (hφm.comp measurable_fst) (hφm.comp measurable_snd)).mem.iff hSm).not
  · -- exactly one direction
    have h1 : S x y ↔ S y x := ⟨hSs x y, hSs y x⟩
    have h2 : φ x < φ y ↔ ¬φ y < φ x := ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) (hφ.ne e.ne)⟩
    have h3 : G.Adj y x := e.symm
    simp only [e, h3, true_and, h1, h2]
    tauto
  · -- the new outgoing edges are the symmetric difference
    have hSf : {y | S x y}.Finite := (hG.finite x).subset fun y h => hSa x y h
    have h1 : {y | G.Adj x y ∧ ¬(φ x < φ y ↔ S x y)} = ((symmDiff (hOf x).toFinset hSf.toFinset : Finset X) : Set X) := by
      ext y
      rw [Finset.mem_coe, Finset.mem_symmDiff, (hOf x).mem_toFinset, hSf.mem_toFinset]
      simp only [O, mem_ofPred_eq]
      have := hSa x y
      tauto
    have h2 : (symmDiff (hOf x).toFinset hSf.toFinset).card = ((hOf x).toFinset \ hSf.toFinset).card + (hSf.toFinset \ (hOf x).toFinset).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h4 := Finset.card_sdiff_add_card_inter (hOf x).toFinset hSf.toFinset
    have h5 := Finset.card_sdiff_add_card_inter hSf.toFinset (hOf x).toFinset
    rw [Finset.inter_comm] at h5
    rw [h1, ncard_coe_finset, h2]
    have h3 := hSp x hx
    rw [mem_ofPred_eq, ncard_eq_toFinset_card _ hSf, ncard_eq_toFinset_card _ (hOf x), Nat.odd_iff, Nat.odd_iff] at h3
    rw [Nat.even_iff]; omega

section Delete

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] {ℓ : X → X → Fin 4} {port : Fin 4 → Fin 5}

/-- **Exact counts.** Deleting the outgoing port of every base edge for an orientation with even outdegrees
gives a Borel set of measure `2 / 5` and odd-component count `1 / 5`. -/
theorem clique_exact_counts (hG : R.IsGraph G) (hac : G.IsAcyclic) (hreg : ∀ x, (G.neighborSet x).ncard = 4) (hℓ : IsLabeling G ℓ)
    (hport : Injective port) :
    ∃ A, MeasurableSet A ∧ (fiberMeasure (Fin 5) μ).real A = 2 / 5 ∧
      (omega (fiberMeasure (Fin 5) μ) (replace G ℓ ⊤ port) A).toReal = 1 / 5 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  obtain ⟨Z, D, hZ, hZ0, hZs, hDm, hDa, hDs, hDe⟩ := exists_even_orientation hG hφ.injective hφ.measurable hac hreg
  set G' := replace G ℓ ⊤ port with hG'
  have hG1 : (R.fiber (Fin 5)).IsGraph G' := isGraph_replace hG hℓ
  -- the outgoing ports
  let A : Set (X × Fin 5) := {q | ∃ y, D q.1 y ∧ q.2 = port (ℓ q.1 y)}
  have hA : MeasurableSet A := by
    have h1 : A = {q : X × Fin 5 | ∃ y, R.r q.1 y ∧ (D q.1 y ∧ q.2 = port (ℓ q.1 y))} := by
      ext q; exact ⟨fun ⟨y, h2, h3⟩ => ⟨y, hG.rel (hDa _ _ h2), h2, h3⟩, fun ⟨y, _, h2⟩ => ⟨y, h2⟩⟩
    rw [h1]
    have m1 : Measurable fun q : (X × Fin 5) × X => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (R.measurable_exists measurable_fst ((hDm.comp m1).and
      ((measurable_snd.comp measurable_fst).eq ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp m1))))).setOf
  -- for a base edge `x y` exactly one of the two ports is deleted
  have hAiff : ∀ x y, G.Adj x y → ((x, port (ℓ x y)) ∈ A ↔ D x y) := fun x y e => by
    constructor
    · rintro ⟨y', h1, h2⟩
      rwa [hℓ.injOn e (hDa _ _ h1) (hport h2)]
    · exact fun h => ⟨y, h, rfl⟩
  -- the measure of the deleted set
  have hAμ : (fiberMeasure (Fin 5) μ).real A ≤ 2 / 5 := by
    let P : Set (X × Fin 5) := univ ×ˢ range port
    have hP : MeasurableSet P := MeasurableSet.univ.prod (Set.toFinite _).measurableSet
    have hAP : A ⊆ P := by rintro ⟨x, u⟩ ⟨y, -, h⟩; exact ⟨mem_univ _, _, h.symm⟩
    have hPμ : (fiberMeasure (Fin 5) μ).real P = 4 / 5 := by
      rw [measureReal_def, fiberMeasure, Measure.prod_prod, measure_univ, one_mul, uniform, _root_.smul_apply,
        Measure.count_apply (Set.toFinite _).measurableSet, ← image_univ, hport.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      norm_num
    -- every outgoing port has a partner that is not an outgoing port
    have h1 : fiberMeasure (Fin 5) μ A ≤ fiberMeasure (Fin 5) μ (P \ A) := by
      refine (R.fiber (Fin 5)).measure_le_of_injOn
        (S := fun q q' => G.Adj q.1 q'.1 ∧ q.2 = port (ℓ q.1 q'.1) ∧ q'.2 = port (ℓ q'.1 q.1)) ?_ (fun q q' h => hG.rel h.1) hA (hP.diff hA) ?_ ?_
      · have m1 : Measurable fun q : (X × Fin 5) × (X × Fin 5) => (q.1.1, q.2.1) :=
          (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
        refine (hG.measurable.comp m1).and (Measurable.and ?_ ?_)
        · exact (measurable_snd.comp measurable_fst).eq ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp m1))
        · exact (measurable_snd.comp measurable_snd).eq
            ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp (_root_.measurable_swap.comp m1)))
      · rintro ⟨x, u⟩ ⟨y, h2, h3⟩
        have e := hDa _ _ h2
        refine ⟨(y, port (ℓ y x)), ⟨⟨mem_univ _, _, rfl⟩, fun h4 => ?_⟩, e, h3, rfl⟩
        exact (hDs _ _ e).1 h2 ((hAiff y x e.symm).1 h4)
      · rintro ⟨y, v⟩ _ ⟨x, u⟩ _ ⟨x', u'⟩ _ ⟨e, h2, h3⟩ ⟨e', h4, h5⟩
        simp only at e h2 h3 e' h4 h5
        obtain rfl : x = x' := hℓ.injOn e.symm e'.symm (hport (h3.symm.trans h5))
        rw [h2, h4]
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    have h3 := measureReal_sdiff_add_inter (μ := fiberMeasure (Fin 5) μ) (s := P) hA
    rw [inter_eq_right.2 hAP, hPμ] at h3
    change (fiberMeasure (Fin 5) μ).real A ≤ (fiberMeasure (Fin 5) μ).real (P \ A) at h2
    linarith
  -- a position that is not a port
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∉ range port := by
    by_contra! h
    have h1 := Fintype.card_le_of_surjective port h
    simp at h1
  have hv₀A : ∀ x, (x, v₀) ∉ A := fun x ⟨y, _, h⟩ => hv₀ ⟨_, h.symm⟩
  -- the component of this position consists of the surviving points of the clique
  have hcomp : ∀ x, comp G' A (x, v₀) = {q | q.1 = x ∧ q ∉ A} := by
    intro x
    refine Subset.antisymm (comp_subset_of_closed ⟨rfl, hv₀A x⟩ ?_) ?_
    · rintro ⟨x', u⟩ ⟨rfl, hu⟩ ⟨y, v⟩ e hv
      rcases e with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact ⟨h1.symm, hv⟩
      · simp only at h1 h2 h3
        exfalso
        subst h2 h3
        exact ((hAiff _ _ h1.symm).not.1 hv) (by_contra fun h4 => ((hAiff _ _ h1).not.1 hu) ((hDs _ _ h1).2 h4))
    · rintro ⟨x', u⟩ ⟨rfl, hu⟩
      by_cases h : v₀ = u
      · rw [← h]; exact mem_comp_self
      · exact (adj_comp (hv₀A _) mem_comp_self (show G'.Adj (x', v₀) (x', u) from .inl ⟨rfl, (SimpleGraph.top_adj _ _).2 h⟩)).resolve_left hu
  have hodd : ∀ x ∉ Z, comp G' A (x, v₀) ∈ oddComps G' A := by
    intro x hx
    refine ⟨_, hv₀A x, rfl, ?_, ?_⟩
    · rw [hcomp]
      exact ((finite_singleton x).prod (Set.toFinite (univ : Set (Fin 5)))).subset fun q hq => ⟨hq.1, mem_univ _⟩
    · -- the number of the surviving points
      let W : Finset (Fin 5) := Finset.univ.filter fun u => (x, u) ∈ A
      have h1 : comp G' A (x, v₀) = Prod.mk x '' ((Wᶜ : Finset (Fin 5)) : Set (Fin 5)) := by
        rw [hcomp]
        ext ⟨x', u⟩
        constructor
        · rintro ⟨rfl, hu⟩; exact ⟨u, by simpa [W] using hu, rfl⟩
        · rintro ⟨u', hu', h2⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact ⟨rfl, by simpa [W] using hu'⟩
      have h2 : W.card = {y | D x y}.ncard := by
        have h3 : ((W : Finset (Fin 5)) : Set (Fin 5)) = (fun y => port (ℓ x y)) '' {y | D x y} := by
          ext u; simp only [W, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_image, A]
          exact ⟨fun ⟨y, h4, h5⟩ => ⟨y, h4, h5.symm⟩, fun ⟨y, h4, h5⟩ => ⟨y, h4, h5.symm⟩⟩
        rw [← ncard_coe_finset, h3]
        exact InjOn.ncard_image fun y hy z hz h => hℓ.injOn (hDa _ _ hy) (hDa _ _ hz) (hport h)
      rw [h1, ncard_image_of_injective _ (Prod.mk_right_injective x), ncard_coe_finset]
      have h3 := Finset.card_add_card_compl W
      rw [Fintype.card_fin, h2] at h3
      have h4 := hDe x hx
      rw [Nat.odd_iff]; rw [Nat.even_iff] at h4; omega
  -- one component in almost every clique
  have hω : (1 : ℝ) / 5 ≤ (omega (fiberMeasure (Fin 5) μ) G' A).toReal := by
    let T : Set (X × Fin 5) := Zᶜ ×ˢ {v₀}
    have hT : MeasurableSet T := hZ.compl.prod (measurableSet_singleton _)
    have h1 : fiberMeasure (Fin 5) μ T ≤ omega (fiberMeasure (Fin 5) μ) G' A := by
      refine (measure_mono fun q hq => ?_).trans ((isFam_oddComps hG1 hA).le_count hT ?_)
      · obtain ⟨x, u⟩ := q
        obtain ⟨hx, hu⟩ := hq
        have hu' : u = v₀ := hu
        subst hu'
        exact ⟨⟨_, hodd x hx, mem_comp_self⟩, hx, rfl⟩
      · rintro K hK ⟨x, u⟩ hx ⟨y, v⟩ hy ⟨_, hu⟩ ⟨_, hv⟩
        have hu' : u = v₀ := hu
        have hv' : v = v₀ := hv
        subst hu' hv'
        rw [(mem_oddComps_iff hK hx).2, hcomp] at hy
        rw [show y = x from hy.1]
    have h2 : fiberMeasure (Fin 5) μ T = (5 : ℝ≥0∞)⁻¹ := by
      rw [fiberMeasure_level, (prob_compl_eq_one_iff hZ).2 hZ0, mul_one, Fintype.card_fin]; rfl
    have h3 := ENNReal.toReal_mono (omega_ne_top hG1 hA) h1
    rw [h2, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h3
    linarith
  -- The upper bound in (2) forces both estimates to be equalities.
  have hupper : (omega (fiberMeasure (Fin 5) μ) G' A).toReal ≤ 1 / 2 * (fiberMeasure (Fin 5) μ).real A :=
    clique_strictTutte hG hac hreg hℓ hport A hA
  refine ⟨A, hA, ?_, ?_⟩
  · linarith only [hAμ, hω, hupper]
  · linarith only [hAμ, hω, hupper]

/-- **No smaller constant.** The deletion attaining the exact counts forces the constant in (2) to be at least `1 / 2`. -/
theorem half_le_of_clique (hG : R.IsGraph G) (hac : G.IsAcyclic) (hreg : ∀ x, (G.neighborSet x).ncard = 4) (hℓ : IsLabeling G ℓ)
    (hport : Injective port) {c : ℝ} (hc : StrictTutte (fiberMeasure (Fin 5) μ) (replace G ℓ ⊤ port) c) : 1 / 2 ≤ c := by
  obtain ⟨A, hA, hAμ, hω⟩ := clique_exact_counts hG hac hreg hℓ hport
  have h := hc A hA
  rw [hAμ, hω] at h
  linarith

end Delete

/-- **Proposition 13.** Let `G` be a four-regular acyclic graph that is given by countably many Borel isomorphisms between Borel subsets that
preserve `μ`. Replace every vertex by a clique with five vertices, label the four edges at every vertex by different ports, and use the product
with the uniform measure on the five positions. The new graph is again given by countably many such maps, the least constant in (2) is
`1 / 2`, and a Borel matching covers almost every vertex. -/
theorem proposition13 [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) (hac : G.IsAcyclic) (hreg : ∀ x, deg G x = 4) {ℓ : X → X → Fin 4} (hℓ : IsLabeling G ℓ)
    {port : Fin 4 → Fin 5} (hport : Injective port) :
    (∃ h', IsGivenBy (replace G ℓ ⊤ port) (fiberMeasure (Fin 5) μ) h') ∧
      IsLeast {c : ℝ | StrictTutte (fiberMeasure (Fin 5) μ) (replace G ℓ ⊤ port) c} (1 / 2) ∧
      ∃ m : X × Fin 5 → X × Fin 5, IsMatching (replace G ℓ ⊤ port) m ∧ Measurable m ∧ ∀ᵐ q ∂fiberMeasure (Fin 5) μ, m q ≠ q := by
  have hG' := hG.isGraph hfin
  refine ⟨(isGraph_replace hG' hℓ).exists_isGivenBy, ⟨clique_strictTutte hG' hac hreg hℓ hport, fun c hc => half_le_of_clique hG' hac hreg hℓ hport hc⟩, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  obtain ⟨Z, hZ, hZ0, hZs, hsel⟩ := exists_selection hG' hφ.injective hφ.measurable hac hreg
  obtain ⟨S, hSm, hSs, hSa, hSp⟩ := hsel univ MeasurableSet.univ
  exact clique_matching hG' hℓ hport (by rw [Fintype.card_fin]; decide) hZ hZ0 hZs hSm hSs hSa fun x hx => (hSp x hx).2 (mem_univ x)

end Paper10
