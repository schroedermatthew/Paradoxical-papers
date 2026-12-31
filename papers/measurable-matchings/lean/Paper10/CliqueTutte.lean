import Paper10.CliqueMatching
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Paper 10: the strict Tutte condition for the graph with cliques (proof of Proposition 13)

Every vertex of a four-regular forest is replaced by a clique with four ports. A finite odd component `K` of the graph that is left after
deleting `A` meets the cliques of finitely many base vertices. At least four base edges leave this set, and each of them has a deleted port
next to `K` (`four_le_ports`). A deleted port is next to at most two components, one inside its clique and one across its external edge. So
the measure of the components is at most half of the measure of `A` (`clique_strictTutte`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X V : Type*} {G : SimpleGraph X}

section Ports

variable [MeasurableSpace X] [Fintype V] {ℓ : X → X → Fin 4} {port : Fin 4 → V} {A : Set (X × V)} {K : Set (X × V)}

/-- At least four deleted points are neighbors of a finite odd component. -/
theorem four_le_ports (hac : G.IsAcyclic) (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, (G.neighborSet x).ncard = 4)
    (hℓ : IsLabeling G ℓ) (hport : Injective port) (hK : K ∈ oddComps (replace G ℓ ⊤ port) A) :
    (4 : ℕ∞) ≤ {q | (∃ v ∈ K, (replace G ℓ ⊤ port).Adj q v) ∧ q ∈ A}.encard := by
  classical
  set G' := replace G ℓ ⊤ port with hG'
  -- the base vertices whose cliques meet `K`
  let M : Set X := Prod.fst '' K
  have hKf : K.Finite := by obtain ⟨-, -, -, h, -⟩ := hK; exact h
  have hKA : ∀ q ∈ K, q ∉ A := fun q hq => (mem_oddComps_iff hK hq).1
  have hcl : ∀ q ∈ K, ∀ q', G'.Adj q q' → q' ∉ A → q' ∈ K := by
    intro q hq q' e hq'
    obtain ⟨h1, h2⟩ := mem_oddComps_iff hK hq
    rw [h2]; exact (adj_comp h1 mem_comp_self e).resolve_left hq'
  have hM : M.Finite := hKf.image _
  have hMne : M.Nonempty := by
    obtain ⟨x, _, h1, _⟩ := hK
    exact ⟨x.1, x, h1 ▸ mem_comp_self, rfl⟩
  have h4 : 4 ≤ (edgesOut G M).ncard := by
    have h1 := forest_edgesOut hac hfin hreg hM hMne
    have h2 := (ncard_pos hM).2 hMne
    omega
  -- the surviving points of these cliques belong to `K`
  have hin : ∀ x ∈ M, ∀ u, (x, u) ∉ A → (x, u) ∈ K := by
    rintro _ ⟨⟨x, u'⟩, hq, rfl⟩ u hu
    by_cases h : u' = u
    · exact h ▸ hq
    · exact hcl _ hq _ (.inl ⟨rfl, (SimpleGraph.top_adj u' u).2 h⟩) hu
  -- the deleted port of a base edge that leaves `M`
  let f : X × X → X × V := fun e => if (e.1, port (ℓ e.1 e.2)) ∈ A then (e.1, port (ℓ e.1 e.2)) else (e.2, port (ℓ e.2 e.1))
  have hf : ∀ e ∈ edgesOut G M, (∃ v ∈ K, G'.Adj (f e) v) ∧ f e ∈ A := by
    rintro ⟨x, y⟩ ⟨hx, hy, e⟩
    simp only at hx hy e
    have he : G'.Adj (y, port (ℓ y x)) (x, port (ℓ x y)) := .inr ⟨e.symm, rfl, rfl⟩
    by_cases h : (x, port (ℓ x y)) ∈ A
    · simp only [f, ite_eq_left h]
      obtain ⟨⟨x', u⟩, hq, rfl⟩ := hx
      refine ⟨⟨_, hq, .inl ⟨rfl, (SimpleGraph.top_adj _ _).2 fun h' => hKA _ hq ?_⟩⟩, h⟩
      simp only at h' h ⊢
      rw [← h']; exact h
    · simp only [f, ite_eq_right h]
      have h1 := hin x hx _ h
      exact ⟨⟨_, h1, he⟩, by_contra fun h2 => hy ⟨_, hcl _ h1 _ he.symm h2, rfl⟩⟩
  have hinj : InjOn f (edgesOut G M) := by
    rintro ⟨x, y⟩ ⟨hx, hy, e⟩ ⟨x', y'⟩ ⟨hx', hy', e'⟩ h
    simp only at hx hy e hx' hy' e'
    simp only [f] at h
    split_ifs at h with h1 h2 h2 <;> obtain ⟨h3, h4⟩ := Prod.mk.inj h
    · subst h3; rw [hℓ.injOn e e' (hport h4)]
    · exact absurd (h3 ▸ hx) hy'
    · exact absurd (h3 ▸ hx') hy
    · subst h3; rw [hℓ.injOn e.symm e'.symm (hport h4)]
  calc (4 : ℕ∞) ≤ ((edgesOut G M).ncard : ℕ∞) := by exact_mod_cast h4
    _ = (edgesOut G M).encard := (finite_edgesOut hfin hM).cast_ncard_eq
    _ = (f '' edgesOut G M).encard := hinj.encard_image.symm
    _ ≤ _ := encard_le_encard (by rintro _ ⟨e, he, rfl⟩; exact hf e he)

end Ports

variable [MeasurableSpace X] {μ : Measure X} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
  [IsProbabilityMeasure μ] [StandardBorelSpace X] {R : MPRel μ} {ℓ : X → X → Fin 4} {port : Fin 4 → V}

/-- **Condition (2) with the constant `1 / 2`.** -/
theorem clique_strictTutte (hG : R.IsGraph G) (hac : G.IsAcyclic) (hreg : ∀ x, (G.neighborSet x).ncard = 4) (hℓ : IsLabeling G ℓ)
    (hport : Injective port) : StrictTutte (fiberMeasure V μ) (replace G ℓ ⊤ port) (1 / 2) := by
  intro A hA
  set G' := replace G ℓ ⊤ port with hG'
  have hG1 : (R.fiber V).IsGraph G' := isGraph_replace hG hℓ
  have hfam := isFam_oddComps hG1 hA
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real (X × V)
  -- one point in every odd component
  obtain ⟨T, hTs, hT, hT1⟩ := hfam.exists_transversal hφ.injective hφ.measurable
  have hTK : ∀ t ∈ T, comp G' A t ∈ oddComps G' A ∧ t ∉ A := fun t ht => by
    obtain ⟨K, hK, htK⟩ := hTs ht
    obtain ⟨h1, h2⟩ := mem_oddComps_iff hK htK
    exact ⟨h2 ▸ hK, h1⟩
  have hTu : ∀ t ∈ T, ∀ t' ∈ T, comp G' A t = comp G' A t' → t = t' := fun t ht t' ht' h =>
    (hT1 _ (hTK t ht).1).unique ⟨mem_comp_self, ht⟩ ⟨h ▸ mem_comp_self, ht'⟩
  have hcomp : ∀ t ∈ T, ∀ v ∈ comp G' A t, comp G' A v = comp G' A t ∧ v ∉ A := fun t ht v hv =>
    ⟨comp_eq_of_mem hv, notMem_of_mem_comp (hTK t ht).2 hv⟩
  have hSm : Measurable fun q : (X × V) × (X × V) => ∃ v ∈ comp G' A q.1, G'.Adj q.2 v := by
    have h1 : (fun q : (X × V) × (X × V) => ∃ v ∈ comp G' A q.1, G'.Adj q.2 v) =
        fun q => ∃ v, (R.fiber V).r q.1 v ∧ (v ∈ comp G' A q.1 ∧ G'.Adj q.2 v) := by
      funext q
      exact propext ⟨fun ⟨v, h1, h2⟩ => ⟨v, rel_of_mem_comp hG1 hA h1, h1, h2⟩, fun ⟨v, _, h⟩ => ⟨v, h⟩⟩
    rw [h1]
    refine (R.fiber V).measurable_exists measurable_fst (Q := fun q v => v ∈ comp G' A q.1 ∧ G'.Adj q.2 v) ?_
    exact ((measurable_comp hG1 hA).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).and
      (hG1.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 : (4 : ℝ≥0∞) * fiberMeasure V μ T ≤ 2 * fiberMeasure V μ A := by
    refine (R.fiber V).mul_measure_le (S := fun t q => ∃ v ∈ comp G' A t, G'.Adj q v) hSm ?_ hT hA ?_ ?_
    · rintro t q ⟨v, h2, h3⟩
      exact (R.fiber V).equiv.trans (rel_of_mem_comp hG1 hA h2) (hG1.rel h3.symm)
    · intro t ht
      have h2 := four_le_ports hac hG.finite hreg hℓ hport (hTK t ht).1
      exact_mod_cast ENat.toENNReal_le.2 h2
    · rintro ⟨x, u⟩ _
      -- the components next to `(x, u)` inside its clique and across its external edge
      let T₁ : Set (X × V) := {t | t ∈ T ∧ ∃ u', (x, u') ∈ comp G' A t}
      let T₂ : Set (X × V) := {t | t ∈ T ∧ ∃ y, G.Adj x y ∧ u = port (ℓ x y) ∧ (y, port (ℓ y x)) ∈ comp G' A t}
      have h2 : {t | (∃ v ∈ comp G' A t, G'.Adj (x, u) v) ∧ t ∈ T} ⊆ T₁ ∪ T₂ := by
        rintro t ⟨⟨⟨y, u'⟩, h3, h4⟩, ht⟩
        rcases h4 with ⟨h5, _⟩ | ⟨h5, h6, h7⟩
        · simp only at h5; subst h5; exact .inl ⟨ht, u', h3⟩
        · simp only at h5 h6 h7; subst h7; exact .inr ⟨ht, y, h5, h6, h3⟩
      have h3 : T₁.encard ≤ 1 := by
        rw [encard_le_one_iff]
        rintro t t' ⟨ht, u₁, h4⟩ ⟨ht', u₂, h5⟩
        refine hTu t ht t' ht' ?_
        obtain ⟨h6, h7⟩ := hcomp t ht _ h4
        obtain ⟨h8, h9⟩ := hcomp t' ht' _ h5
        rw [← h6, ← h8]
        by_cases h10 : u₁ = u₂
        · rw [h10]
        · exact (comp_eq_of_mem ((adj_comp h7 mem_comp_self
            (show G'.Adj (x, u₁) (x, u₂) from .inl ⟨rfl, (SimpleGraph.top_adj u₁ u₂).2 h10⟩)).resolve_left h9)).symm
      have h4 : T₂.encard ≤ 1 := by
        rw [encard_le_one_iff]
        rintro t t' ⟨ht, y, e, h5, h6⟩ ⟨ht', y', e', h7, h8⟩
        obtain rfl : y = y' := hℓ.injOn e e' (hport (h5.symm.trans h7))
        refine hTu t ht t' ht' ?_
        rw [← (hcomp t ht _ h6).1, ← (hcomp t' ht' _ h8).1]
      have h5 : {t | (∃ v ∈ comp G' A t, G'.Adj (x, u) v) ∧ t ∈ T}.encard ≤ 2 := by
        refine (encard_le_encard h2).trans ((encard_union_le _ _).trans ?_)
        calc T₁.encard + T₂.encard ≤ 1 + 1 := add_le_add h3 h4
          _ = 2 := by norm_num
      exact_mod_cast ENat.toENNReal_le.2 h5
  have h2 : omega (fiberMeasure V μ) G' A = fiberMeasure V μ T := hfam.count_eq_measure hT hTs hT1
  rw [h2]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ A)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at h3
  change (fiberMeasure V μ T).toReal ≤ 1 / 2 * (fiberMeasure V μ A).toReal
  linarith

end Paper10
