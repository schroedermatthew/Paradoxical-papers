import Paper10.Completion
import Paper10.PropFourteen

/-!
# Paper 10. Two sides measurable for the completion

A Borel representative of a side need only color the edges outside an invariant Borel null set.
In Section 9 we count the cuts there. In Proposition 14 we delete the entire fiber over each
exceptional point. The deletion witnessing equality is Borel in the original product space.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} {G : SimpleGraph X} {S : Set X} {d : ℕ}

section Regular

variable {R : MPRel μ} [MeasurableEq X]

private theorem cut_completed_side (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d)
    (hS : NullMeasurableSet S μ) (hsides : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S)) :
    cut μ G S Sᶜ = d * μ S := by
  rw [cut, ← setLIntegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem₀ hS] with x hx
  have he : G.neighborSet x ∩ Sᶜ = G.neighborSet x :=
    inter_eq_left.2 fun y e => (hsides x y e).1 hx
  simp only [he, encard_eq_deg hG, hreg]

/-- The two sides have equal measure. Deleting either side leaves singleton components. -/
theorem two_sides_completed [IsFiniteMeasure μ] (hG : R.IsGraph G) (hd : 0 < d)
    (hreg : ∀ x, deg G x = d) (hS : NullMeasurableSet S μ)
    (hsides : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S)) :
    μ S = μ Sᶜ ∧ omega μ G S = μ S := by
  obtain ⟨B, Z, hB, hZ, hZ0, hZs, hSB⟩ := R.exists_borel hS
  have hSc : ∀ x ∉ Z, (x ∈ Sᶜ ↔ x ∈ Bᶜ) := fun x hx => (hSB x hx).not
  have hrev : ∀ x y, G.Adj x y → (x ∈ Sᶜ ↔ y ∉ Sᶜ) := fun x y e => (hsides x y e).not
  have hμ : μ S = μ Sᶜ := by
    apply (ENNReal.mul_right_inj (by exact_mod_cast hd.ne' : (d : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top d)).1
    have hc := cut_completed_side hG hreg hS.compl hrev
    rw [compl_compl] at hc
    rw [← cut_completed_side hG hreg hS hsides, ← hc, cut_congr_off hG hZs hZ0 hSB hSc,
      cut_congr_off hG hZs hZ0 hSc hSB, cut_symm hG hB hB.compl]
  refine ⟨hμ, ?_⟩
  have hae : Sᶜ =ᵐ[μ] Bᶜ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx using hSc x hx
  rw [omega_congr_off hG hZs hZ0 hSB, hμ, measure_congr hae]
  refine le_antisymm (omega_le hG hB) ?_
  rw [← measure_sdiff_null (s := Bᶜ) hZ0]
  refine measure_le_omega hG hB (hB.compl.diff hZ) (fun _ hx => hx.1) ?_
  intro x hx y e
  have hy : y ∉ Z := fun hz => hx.2 (hZs y x (hG.rel e.symm) hz)
  exact (hSB y hy).1 ((hsides y x e.symm).2 ((hSc x hx.2).2 hx.1))

/-- Section 9 for two sides measurable in the completion of the original probability space. -/
theorem not_strictTutte_of_two_sides_completed [IsProbabilityMeasure μ] (hG : R.IsGraph G)
    (hd : 0 < d) (hreg : ∀ x, deg G x = d) (hS : NullMeasurableSet S μ)
    (hsides : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S)) :
    μ.real S = 1 / 2 ∧ (omega μ G S).toReal = 1 / 2 ∧ ∀ c < 1, ¬StrictTutte μ G c := by
  obtain ⟨hμ, hω⟩ := two_sides_completed hG hd hreg hS hsides
  have hhalf : μ.real S = 1 / 2 := by
    obtain ⟨B, hB, hSB⟩ := hS
    have hBc : Sᶜ =ᵐ[μ] Bᶜ := by filter_upwards [hSB] with x hx using hx.not
    have hsum := probReal_add_probReal_compl (μ := μ) hB
    rw [← measureReal_congr hSB, ← measureReal_congr hBc, measureReal_def, measureReal_def, ← hμ] at hsum
    rw [measureReal_def]
    linarith
  have homega : (omega μ G S).toReal = 1 / 2 := by rw [hω]; exact hhalf
  refine ⟨hhalf, homega, fun c hc h => ?_⟩
  have hbad := (strictTutte_iff hG).1 h S hS
  rw [homega, hhalf] at hbad
  linarith

end Regular

section Fibers

variable {H : SimpleGraph V}

/-- Choose a representative of each odd component in a fiber. -/
private theorem finite_odd_reps (H : SimpleGraph V) (T : Set V) :
    ∃ C : Set V, C.ncard = (oddComps H T).ncard ∧ C ⊆ ⋃₀ oddComps H T ∧
      ∀ K ∈ oddComps H T, ∃! v, v ∈ K ∧ v ∈ C := by
  have hex : ∀ K : oddComps H T, ∃ v, v ∈ (K : Set V) := by
    rintro ⟨_, v, _, rfl, _, _⟩
    exact ⟨v, mem_comp_self⟩
  choose f hf using hex
  have key : ∀ K L : oddComps H T, f L ∈ (K : Set V) → K = L := by
    intro K L h
    exact Subtype.ext ((mem_oddComps_iff K.2 h).2.trans (mem_oddComps_iff L.2 (hf L)).2.symm)
  have hi : Injective f := fun K L h => key K L (h ▸ hf K)
  refine ⟨range f, by rw [ncard_range_of_injective hi, Nat.card_coe_set_eq], ?_, ?_⟩
  · rintro _ ⟨K, rfl⟩
    exact ⟨K, K.2, hf K⟩
  · intro K hK
    let k : oddComps H T := ⟨K, hK⟩
    refine ⟨f k, ⟨hf k, mem_range_self k⟩, ?_⟩
    rintro _ ⟨h, L, rfl⟩
    exact congrArg f (key k L h).symm

variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Count odd components by their representatives on the fibers over the complement of `Z`.
All vertices over the exceptional set have been deleted. -/
private theorem omega_of_good_fibers [StandardBorelSpace X] [IsProbabilityMeasure μ] [Nonempty V]
    {R : MPRel μ} {F : SimpleGraph (X × V)} (hF : (R.fiber V).IsGraph F)
    {A W : Set (X × V)} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {Z : Set X} {T C : X → Set V}
    (hdel : ∀ x v, (x, v) ∉ A ↔ x ∉ Z ∧ v ∉ T x)
    (hrep : ∀ x v, (x, v) ∈ W ↔ x ∉ Z ∧ v ∈ C x)
    (hC : ∀ x, C x ⊆ ⋃₀ oddComps H (T x) ∧ ∀ K ∈ oddComps H (T x), ∃! v, v ∈ K ∧ v ∈ C x)
    (hcomp : ∀ x ∉ Z, ∀ v ∉ T x, comp F A (x, v) = Prod.mk x '' comp H (T x) v) :
    omega (fiberMeasure V μ) F A = fiberMeasure V μ W := by
  have hodd : ∀ K, K ∈ oddComps F A ↔ ∃ x ∉ Z, ∃ L ∈ oddComps H (T x), K = Prod.mk x '' L := by
    intro K
    constructor
    · rintro ⟨⟨x, u⟩, hu, rfl, _, hodd⟩
      obtain ⟨hx, hv⟩ := (hdel x u).1 hu
      rw [hcomp x hx u hv, ncard_image_of_injective _ (Prod.mk_right_injective x)] at hodd
      exact ⟨x, hx, _, ⟨u, hv, rfl, toFinite _, hodd⟩, hcomp x hx u hv⟩
    · rintro ⟨x, hx, _, ⟨u, hu, rfl, hf, hodd⟩, rfl⟩
      refine ⟨(x, u), (hdel x u).2 ⟨hx, hu⟩, (hcomp x hx u hu).symm, hf.image _, ?_⟩
      rwa [ncard_image_of_injective _ (Prod.mk_right_injective x)]
  refine (isFam_oddComps hF hA).count_eq_measure hW ?_ ?_
  · rintro ⟨x, u⟩ hu
    obtain ⟨hx, hv⟩ := (hrep x u).1 hu
    obtain ⟨L, hL, huL⟩ := (hC x).1 hv
    exact ⟨_, (hodd _).2 ⟨x, hx, L, hL, rfl⟩, u, huL, rfl⟩
  · intro K hK
    obtain ⟨x, hx, L, hL, rfl⟩ := (hodd K).1 hK
    obtain ⟨v, ⟨hvL, hv⟩, huniq⟩ := (hC x).2 L hL
    refine ⟨(x, v), ⟨⟨v, hvL, rfl⟩, (hrep x v).2 ⟨hx, hv⟩⟩, ?_⟩
    rintro _ ⟨⟨w, hwL, rfl⟩, hw⟩
    exact congrArg (Prod.mk x) (huniq w ⟨hwL, ((hrep x w).1 hw).2⟩)

end Fibers

variable {H : SimpleGraph V}

/-- Proposition 14 for a side measurable in the completion. The witness against (2) is Borel. -/
theorem proposition14_completed [StandardBorelSpace X] [IsProbabilityMeasure μ] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite)
    (hd : 0 < d) (hreg : ∀ x, deg G x = d)
    (hS : NullMeasurableSet S μ) (hsides : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S))
    {ℓ : X → X → Fin d} (hℓ : IsLabeling G ℓ)
    {port : Fin d → V} (hport : Injective port) {r : ℕ}
    (hex : ∃ m, IsMatching H m ∧ ∀ v ∉ range port, m v ≠ v)
    (hr : ∀ m, IsMatching H m → (∀ v ∉ range port, m v ≠ v) → {i | m (port i) = port i}.ncard = r) :
    (∃ h', IsGivenBy (replace G ℓ H port) (fiberMeasure V μ) h') ∧
      (∃ A, MeasurableSet A ∧ 0 < fiberMeasure V μ A ∧
        omega (fiberMeasure V μ) (replace G ℓ H port) A = fiberMeasure V μ A) ∧
      ∀ c < 1, ¬StrictTutte (fiberMeasure V μ) (replace G ℓ H port) c := by
  classical
  have : Nonempty V := ⟨port ⟨0, hd⟩⟩
  have hR := hG.isGraph hfin
  let F := replace G ℓ H port
  have hF : (hG.toRel.fiber V).IsGraph F := isGraph_replace hR hℓ
  -- The two finite deletions. The uncovered vertices are precisely the uncovered ports.
  have hr' : ∀ m, IsMatching H m → (∀ v ∉ range port, m v ≠ v) → {v | m v = v}.ncard = r := by
    intro m hm hmP
    rw [← hr m hm hmP, ← ncard_image_of_injective _ hport]
    congr 1
    ext v
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ : v ∈ range port := by_contra fun h => hmP v h hv
      exact ⟨i, hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  obtain ⟨m, hm, hmP⟩ := hex
  obtain ⟨T₁, S₀, ht₁, hdis, ht₀⟩ := exists_deletions hr' hm hmP
  let T₀ := range port ∪ S₀
  have hPd : (range port).ncard = d := by
    rw [← image_univ, ncard_image_of_injective _ hport, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hT₀ : T₀.ncard = d + S₀.ncard := by rw [ncard_union_eq hdis.symm (toFinite _) (toFinite _), hPd]
  change (oddComps H T₀).ncard + r = S₀.ncard + (range port).ncard at ht₀
  obtain ⟨C₀, hc₀, hsub₀, hrep₀⟩ := finite_odd_reps H T₀
  obtain ⟨C₁, hc₁, hsub₁, hrep₁⟩ := finite_odd_reps H T₁
  have hcount : C₀.ncard + C₁.ncard = T₀.ncard + T₁.ncard := by omega
  -- Transfer the side masses to the Borel representative B.
  obtain ⟨B, Z, hB, hZ, hZ0, hZs, hSB⟩ := hG.toRel.exists_borel hS
  have hae := measure_eq_zero_iff_ae_notMem.1 hZ0
  have he : S =ᵐ[μ] B := by filter_upwards [hae] with x hx using hSB x hx
  have hec : Sᶜ =ᵐ[μ] Bᶜ := by filter_upwards [hae] with x hx using (hSB x hx).not
  have hμ : μ B = μ Bᶜ := by
    rw [← measure_congr he, ← measure_congr hec]
    exact (two_sides_completed hR hd hreg hS hsides).1
  have hμ0 : μ B ≠ 0 := by
    intro h0
    have hsum := prob_add_prob_compl (μ := μ) hB
    rw [← hμ, h0, add_zero] at hsum
    exact zero_ne_one hsum
  -- The exceptional fibers carry zero mass and are invariant for the product relation.
  let D := Z ×ˢ (univ : Set V)
  have hD : MeasurableSet D := hZ.prod MeasurableSet.univ
  have hD0 : fiberMeasure V μ D = 0 := by rw [fiberMeasure, Measure.prod_prod, hZ0, zero_mul]
  have hDs : ∀ p q, (hG.toRel.fiber V).r p q → p ∈ D → q ∈ D :=
    fun p q hq hp => ⟨hZs p.1 q.1 hq hp.1, mem_univ _⟩
  let pieces (L M : Set V) := B ×ˢ L ∪ Bᶜ ×ˢ M
  have hp : ∀ L M, MeasurableSet (pieces L M) := fun _ _ =>
    (hB.prod (toFinite _).measurableSet).union (hB.compl.prod (toFinite _).measurableSet)
  have hpμ : ∀ L M, fiberMeasure V μ (pieces L M) =
      μ B * ((Fintype.card V : ℝ≥0∞)⁻¹ * (L.ncard + M.ncard : ℕ)) := by
    intro L M
    have hdj : Disjoint (B ×ˢ L) (Bᶜ ×ˢ M) := Set.disjoint_left.2 fun _ a b => b.1 a.1
    unfold pieces
    rw [measure_union hdj (hB.compl.prod (toFinite _).measurableSet), fiberMeasure_prod,
      fiberMeasure_prod, ← hμ, ← mul_add, ← mul_add, Nat.cast_add]
  let A := pieces T₀ T₁ ∪ D
  let W := pieces C₀ C₁ \ D
  have hA : MeasurableSet A := (hp _ _).union hD
  have hW : MeasurableSet W := (hp _ _).diff hD
  have hAμ : fiberMeasure V μ A = fiberMeasure V μ (pieces T₀ T₁) := by
    apply measure_congr
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hD0] with q hq using or_iff_left hq
  have hpos : 0 < fiberMeasure V μ A := by
    rw [hAμ, hpμ]
    refine ENNReal.mul_pos hμ0 (mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_)
    exact_mod_cast (show T₀.ncard + T₁.ncard ≠ 0 by omega)
  -- Off Z the original sides determine both the deletion and its representatives.
  let T (x : X) := if x ∈ S then T₀ else T₁
  let C (x : X) := if x ∈ S then C₀ else C₁
  have hmem : ∀ L M x, x ∉ Z → ∀ v, (x, v) ∈ pieces L M ↔ v ∈ if x ∈ S then L else M := by
    intro L M x hx v
    by_cases h : x ∈ S <;> simp [pieces, ← hSB x hx, h]
  have hdel : ∀ x v, (x, v) ∉ A ↔ x ∉ Z ∧ v ∉ T x := by
    intro x v
    by_cases hx : x ∈ Z
    · simp [A, D, hx]
    · simp only [A, mem_union, hmem _ _ x hx, D, mem_prod, mem_univ, and_true, hx, or_false, T, not_false_eq_true, true_and]
  have hrep : ∀ x v, (x, v) ∈ W ↔ x ∉ Z ∧ v ∈ C x := by
    intro x v
    by_cases hx : x ∈ Z
    · simp [W, D, hx]
    · simp only [W, mem_sdiff, hmem _ _ x hx, D, mem_prod, mem_univ, and_true, hx, C, not_false_eq_true, true_and]
  have hC : ∀ x, C x ⊆ ⋃₀ oddComps H (T x) ∧ ∀ K ∈ oddComps H (T x), ∃! v, v ∈ K ∧ v ∈ C x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [T, C, ite_eq_left hx]
      exact ⟨hsub₀, hrep₀⟩
    · simp only [T, C, ite_eq_right hx]
      exact ⟨hsub₁, hrep₁⟩
  have hcomp : ∀ x ∉ Z, ∀ v ∉ T x, comp F A (x, v) = Prod.mk x '' comp H (T x) v := by
    intro x hx v hv
    have hsame : ∀ q ∉ D, (q ∈ A ↔ q ∈ S ×ˢ T₀ ∪ Sᶜ ×ˢ T₁) := by
      rintro ⟨y, u⟩ hy
      have hy' : y ∉ Z := fun hz => hy ⟨hz, mem_univ _⟩
      simp only [A, mem_union, or_iff_left hy, pieces, mem_prod, mem_compl_iff, ← hSB y hy']
    rw [comp_congr_off hF hDs hsame (fun h => hx h.1)]
    exact comp_fiber hsides (subset_union_left : range port ⊆ T₀) x hv
  have homega : omega (fiberMeasure V μ) F A = fiberMeasure V μ A := by
    rw [omega_of_good_fibers hF hA hW hdel hrep hC hcomp]
    unfold W
    rw [measure_sdiff_null hD0, hAμ, hpμ, hpμ, hcount]
  refine ⟨hF.exists_isGivenBy, ⟨A, hA, hpos, homega⟩, fun c hc h => ?_⟩
  have hbad := h A hA
  rw [homega] at hbad
  have hreal : 0 < (fiberMeasure V μ).real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  change (fiberMeasure V μ).real A ≤ c * (fiberMeasure V μ).real A at hbad
  nlinarith

end Paper10
