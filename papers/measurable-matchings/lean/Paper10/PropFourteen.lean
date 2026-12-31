import Paper10.Fiber
import Paper10.PortSets
import Paper10.Regular

/-!
# Paper 10: forcing one number of external edges (Section 10.5, Proposition 14)

Every vertex of a regular graph with two measurable sides is replaced by a fixed finite graph `H` with `d` ports. If all matchings of `H` that
cover the nonports leave the same number of ports uncovered, then condition (2) fails for every `c < 1` (`proposition14`). On the first side
we delete the ports and the set `S₀` of `exists_deletions`, on the second side the set `S₁`. No external edge survives, and the number of the
odd components is equal to the number of the deleted vertices.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X V : Type*} {G : SimpleGraph X} {H : SimpleGraph V}

/-- The graph inside one fiber is a copy of `H`. -/
theorem comap_replace {d : ℕ} (ℓ : X → X → Fin d) (port : Fin d → V) [MeasurableSpace X] [Fintype V] (x : X) :
    (replace G ℓ H port).comap (Prod.mk x) = H := by
  ext u v
  constructor
  · rintro (h | h)
    · exact h.2
    · exact absurd h.1 (G.loopless.irrefl x)
  · exact fun h => .inl ⟨rfl, h⟩

section Fibers

variable [MeasurableSpace X] [Fintype V] {d : ℕ} {ℓ : X → X → Fin d} {port : Fin d → V} {S : Set X} {T₀ T₁ : Set V}

open Classical in
/-- **The components after the deletion.** On the first side of the base graph the set `T₀` is deleted in every fiber, on the second side the
set `T₁`. If `T₀` contains all ports, then every component lies in one fiber. -/
theorem comp_fiber (hsides : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S)) (hT₀ : range port ⊆ T₀) (x : X) {u : V}
    (hu : u ∉ if x ∈ S then T₀ else T₁) : comp (replace G ℓ H port) (S ×ˢ T₀ ∪ Sᶜ ×ˢ T₁) (x, u) = Prod.mk x '' comp H (if x ∈ S then T₀ else T₁) u := by
  have h1 : Prod.mk x ⁻¹' (S ×ˢ T₀ ∪ Sᶜ ×ˢ T₁) = if x ∈ S then T₀ else T₁ := by
    ext v
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd hx h.1, fun h => .inl ⟨hx, h⟩⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h => h.elim (fun h => absurd h.1 hx) fun h => h.2, fun h => .inr ⟨hx, h⟩⟩
  have h2 := comp_image (H := replace G ℓ H port) h1 (fun v hv w e => ?_) hu
  · rw [comap_replace] at h2; exact h2
  · obtain ⟨y, w⟩ := w
    rcases e with ⟨h3, _⟩ | ⟨h3, h4, h5⟩
    · exact .inl ⟨w, by rw [show x = y from h3]⟩
    · simp only at h3 h4 h5
      right
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx] at hv
        exact absurd (hT₀ ⟨_, h4.symm⟩) hv
      · have hy : y ∈ S := by_contra fun h => hx ((hsides x y h3).2 h)
        exact .inl ⟨hy, hT₀ ⟨_, h5.symm⟩⟩

end Fibers

variable [MeasurableSpace X] {μ : Measure X}

/-- The measure of a product with a set of positions. -/
theorem fiberMeasure_prod [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V] [IsFiniteMeasure μ] (B : Set X) (T : Set V) :
    fiberMeasure V μ (B ×ˢ T) = μ B * ((Fintype.card V : ℝ≥0∞)⁻¹ * T.ncard) := by
  rw [fiberMeasure, Measure.prod_prod, uniform, _root_.smul_apply, Measure.count_apply (toFinite T).measurableSet, smul_eq_mul,
    ← (toFinite T).cast_ncard_eq]
  rfl

/-- **Proposition 14.** Let `G` be a regular graph of degree `d > 0` with two measurable sides `S` and `Sᶜ`, given by countably many Borel
isomorphisms between Borel subsets that preserve `μ`. Replace every vertex by a fixed finite graph `H` with `d` ports, attached to the edges by
a labeling. Suppose that a matching of `H` covers all vertices that are not ports, and that every such matching leaves exactly `r` ports
uncovered. Then `ω(A) = μ(A) > 0` for some Borel set `A` of the new graph, and (2) fails for every `c < 1`. -/
theorem proposition14 [StandardBorelSpace X] [IsProbabilityMeasure μ] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) {d : ℕ} (hd : 0 < d) (hreg : ∀ x, deg G x = d)
    {S : Set X} (hS : MeasurableSet S) (hsides : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S)) {ℓ : X → X → Fin d} (hℓ : IsLabeling G ℓ)
    {port : Fin d → V} (hport : Injective port) {r : ℕ} (hex : ∃ m, IsMatching H m ∧ ∀ v ∉ range port, m v ≠ v)
    (hr : ∀ m, IsMatching H m → (∀ v ∉ range port, m v ≠ v) → {i | m (port i) = port i}.ncard = r) :
    (∃ h', IsGivenBy (replace G ℓ H port) (fiberMeasure V μ) h') ∧
      (∃ A, MeasurableSet A ∧ 0 < fiberMeasure V μ A ∧ omega (fiberMeasure V μ) (replace G ℓ H port) A = fiberMeasure V μ A) ∧
      ∀ c < 1, ¬StrictTutte (fiberMeasure V μ) (replace G ℓ H port) c := by
  classical
  have hG' := hG.isGraph hfin
  have : Nonempty V := ⟨port ⟨0, hd⟩⟩
  set G' := replace G ℓ H port with hG'def
  have hG1 : (hG.toRel.fiber V).IsGraph G' := isGraph_replace hG' hℓ
  suffices h : ∃ A, MeasurableSet A ∧ 0 < fiberMeasure V μ A ∧ omega (fiberMeasure V μ) G' A = fiberMeasure V μ A by
    refine ⟨hG1.exists_isGivenBy, h, fun c hc h1 => ?_⟩
    obtain ⟨A, hA, h2, h3⟩ := h
    have h4 := h1 A hA
    rw [h3] at h4
    have h5 : 0 < (fiberMeasure V μ).real A := ENNReal.toReal_pos h2.ne' (measure_ne_top _ _)
    change (fiberMeasure V μ).real A ≤ c * (fiberMeasure V μ).real A at h4
    nlinarith
  -- the uncovered vertices are ports
  have hr' : ∀ m, IsMatching H m → (∀ v ∉ range port, m v ≠ v) → {v | m v = v}.ncard = r := fun m hm hmP => by
    rw [← hr m hm hmP, ← ncard_image_of_injective _ hport]
    congr 1
    ext v
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ : v ∈ range port := by_contra fun h => hmP v h hv
      exact ⟨i, hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  obtain ⟨m, hm, hmP⟩ := hex
  obtain ⟨S₁, S₀, h1, h2, h3⟩ := exists_deletions hr' hm hmP
  set P := range port with hP
  have hPd : P.ncard = d := by rw [hP, ← image_univ, ncard_image_of_injective _ hport, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  let T₀ : Set V := P ∪ S₀
  change (oddComps H T₀).ncard + r = S₀.ncard + P.ncard at h3
  let A : Set (X × V) := S ×ˢ T₀ ∪ Sᶜ ×ˢ S₁
  have hA : MeasurableSet A := (hS.prod (toFinite _).measurableSet).union (hS.compl.prod (toFinite _).measurableSet)
  have hT₀ : T₀.ncard = S₀.ncard + d := by rw [ncard_union_eq h2.symm (toFinite _) (toFinite _), hPd, add_comm]
  -- the two sides have the same measure
  have hμ : μ S = μ Sᶜ := (two_sides hG' hd hreg hS hsides).1
  have hμ0 : 0 < μ S := by
    rw [pos_iff_ne_zero]; intro h4
    have h5 := prob_add_prob_compl (μ := μ) hS
    rw [← hμ, h4, add_zero] at h5; exact zero_ne_one h5
  have hprod : ∀ B C : Set V, fiberMeasure V μ (S ×ˢ B ∪ Sᶜ ×ˢ C) = μ S * ((Fintype.card V : ℝ≥0∞)⁻¹ * (B.ncard + C.ncard : ℕ)) := fun B C => by
    have h4 : Disjoint (S ×ˢ B) (Sᶜ ×ˢ C) := Set.disjoint_left.2 fun q (h4 : q ∈ S ×ˢ B) (h5 : q ∈ Sᶜ ×ˢ C) => h5.1 h4.1
    rw [measure_union h4 (hS.compl.prod (toFinite _).measurableSet), fiberMeasure_prod, fiberMeasure_prod, ← hμ, ← mul_add, ← mul_add,
      Nat.cast_add]
  -- one point in every odd component of `H - B`
  have hrep : ∀ B : Set V, ∃ C : Set V, C.ncard = (oddComps H B).ncard ∧ C ⊆ ⋃₀ oddComps H B ∧ ∀ K ∈ oddComps H B, ∃! v, v ∈ K ∧ v ∈ C := by
    intro B
    have h4 : ∀ K : Set V, ∃ t, K ∈ oddComps H B → t ∈ K := fun K => by
      by_cases hK : K ∈ oddComps H B
      · obtain ⟨x, -, rfl, -⟩ := id hK
        exact ⟨x, fun _ => mem_comp_self⟩
      · exact ⟨Classical.arbitrary V, fun h => absurd h hK⟩
    choose t ht using h4
    have h5 : ∀ K ∈ oddComps H B, ∀ L ∈ oddComps H B, t L ∈ K → K = L := fun K hK L hL h => by
      rw [(mem_oddComps_iff hK h).2, ← (mem_oddComps_iff hL (ht L hL)).2]
    refine ⟨t '' oddComps H B, InjOn.ncard_image fun K hK L hL h => h5 K hK L hL (h ▸ ht K hK), ?_, fun K hK => ⟨t K, ⟨ht K hK, K, hK, rfl⟩, ?_⟩⟩
    · rintro _ ⟨K, hK, rfl⟩; exact ⟨K, hK, ht K hK⟩
    · rintro _ ⟨h6, L, hL, rfl⟩; rw [h5 K hK L hL h6]
  obtain ⟨C₀, hC1, hC2, hC3⟩ := hrep T₀
  obtain ⟨C₁, hD1, hD2, hD3⟩ := hrep S₁
  refine ⟨A, hA, ?_, ?_⟩
  · rw [hprod]
    refine ENNReal.mul_pos hμ0.ne' (mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_)
    exact_mod_cast (show T₀.ncard + S₁.ncard ≠ 0 by omega)
  · -- the odd components are copies of the odd components in the fibers
    have hcomp := fun x (u : V) => comp_fiber (H := H) (ℓ := ℓ) (T₁ := S₁) hsides (subset_union_left : range port ⊆ T₀) x (u := u)
    have hmemA : ∀ x u, (x, u) ∈ A ↔ u ∈ if x ∈ S then T₀ else S₁ := fun x u => by
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd hx h.1, fun h => .inl ⟨hx, h⟩⟩
      · rw [ite_eq_right hx]
        exact ⟨fun h => h.elim (fun h => absurd h.1 hx) fun h => h.2, fun h => .inr ⟨hx, h⟩⟩
    have hodd : ∀ K, K ∈ oddComps G' A ↔ ∃ x, ∃ L ∈ oddComps H (if x ∈ S then T₀ else S₁), K = Prod.mk x '' L := by
      intro K
      constructor
      · rintro ⟨⟨x, u⟩, hu, rfl, h4, h5⟩
        rw [hmemA] at hu
        rw [show comp G' A (x, u) = _ from hcomp x u hu] at h4 h5 ⊢
        rw [ncard_image_of_injective _ (Prod.mk_right_injective x)] at h5
        exact ⟨x, _, ⟨u, hu, rfl, toFinite _, h5⟩, rfl⟩
      · rintro ⟨x, _, ⟨u, hu, rfl, h4, h5⟩, rfl⟩
        refine ⟨(x, u), by rw [hmemA]; exact hu, (hcomp x u hu).symm, h4.image _, ?_⟩
        rwa [ncard_image_of_injective _ (Prod.mk_right_injective x)]
    have hC : ∀ x, (if x ∈ S then C₀ else C₁) ⊆ ⋃₀ oddComps H (if x ∈ S then T₀ else S₁) ∧
        ∀ K ∈ oddComps H (if x ∈ S then T₀ else S₁), ∃! v, v ∈ K ∧ v ∈ if x ∈ S then C₀ else C₁ := fun x => by
      by_cases hx : x ∈ S
      · simp only [ite_eq_left hx]; exact ⟨hC2, hC3⟩
      · simp only [ite_eq_right hx]; exact ⟨hD2, hD3⟩
    have hmemC : ∀ x u, (x, u) ∈ S ×ˢ C₀ ∪ Sᶜ ×ˢ C₁ ↔ u ∈ if x ∈ S then C₀ else C₁ := fun x u => by
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd hx h.1, fun h => .inl ⟨hx, h⟩⟩
      · rw [ite_eq_right hx]
        exact ⟨fun h => h.elim (fun h => absurd h.1 hx) fun h => h.2, fun h => .inr ⟨hx, h⟩⟩
    have h4 : omega (fiberMeasure V μ) G' A = fiberMeasure V μ (S ×ˢ C₀ ∪ Sᶜ ×ˢ C₁) := by
      refine (isFam_oddComps hG1 hA).count_eq_measure
        ((hS.prod (toFinite _).measurableSet).union (hS.compl.prod (toFinite _).measurableSet)) ?_ fun K hK => ?_
      · rintro ⟨x, u⟩ hu
        rw [hmemC] at hu
        obtain ⟨L, hL, hu'⟩ := (hC x).1 hu
        exact ⟨_, (hodd _).2 ⟨x, L, hL, rfl⟩, u, hu', rfl⟩
      · obtain ⟨x, L, hL, rfl⟩ := (hodd K).1 hK
        obtain ⟨v, ⟨h5, h6⟩, h7⟩ := (hC x).2 L hL
        refine ⟨(x, v), ⟨⟨v, h5, rfl⟩, (hmemC x v).2 h6⟩, ?_⟩
        rintro _ ⟨⟨w, h8, rfl⟩, h9⟩
        rw [h7 w ⟨h8, (hmemC x w).1 h9⟩]
    rw [h4, hprod, hprod]
    congr 3
    omega

end Paper10
