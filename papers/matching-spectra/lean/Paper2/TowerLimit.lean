import Mathlib.Topology.ContinuousMap.Compact

/-!
# Passing to the limit in Lemma 7

The input records the temporary homeomorphisms and the permanent transitions of
the tower construction. We prove convergence in both directions, preservation of
clopen values and minimality. TowerBuild supplies the cuts and stacks.
-/

namespace Paper2

open Filter Topology

variable {X Q : Type*} [MetricSpace X]

/-- A chain of temporary cyclic maps. A visit is allowed to use either direction
of an internal transition, never a closing edge. -/
structure TowerSequence (X : Type*) [MetricSpace X] where
  stage : ℕ → X ≃ₜ X
  tops : ℕ → Set X
  bases : ℕ → Set X
  closes : ∀ n, stage n '' tops n = bases n
  fixed : ∀ n m, n ≤ m → ∀ x ∉ tops n, stage m x = stage n x
  small : ∀ ε : ℝ, 0 < ε → ∃ n, (∀ x ∈ tops n, ∀ y ∈ tops n, dist x y < ε) ∧
    (∀ x ∈ bases n, ∀ y ∈ bases n, dist x y < ε)
  visits : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ n z, dist z y < ε ∧
    Relation.EqvGen (fun a b => a ∉ tops n ∧ stage n a = b) x z

namespace TowerSequence

variable (T : TowerSequence X)

/-- Bijectivity and agreement off the old tops force the same image of those tops. -/
theorem stable_image {n m : ℕ} (hnm : n ≤ m) (x : X) :
    T.stage m x ∈ T.bases n ↔ x ∈ T.tops n := by
  rw [← T.closes n, Homeomorph.image_eq_preimage_symm, Set.mem_preimage]
  let z := (T.stage n).symm (T.stage m x)
  have hz : T.stage n z = T.stage m x := (T.stage n).apply_symm_apply _
  constructor
  · intro h
    by_contra hbad
    have he : x = z := (T.stage n).injective ((T.fixed n m hnm x hbad).symm.trans hz.symm)
    exact hbad (he.symm ▸ (show z ∈ T.tops n from h))
  · intro h
    by_contra hbad
    have he : z = x := (T.stage m).injective ((T.fixed n m hnm z hbad).trans hz)
    exact hbad (show z ∈ T.tops n from he.symm ▸ h)

/-- Both sequences are Cauchy for the uniform metric. -/
theorem cauchy [CompactSpace X] :
    CauchySeq (fun n => (⟨T.stage n, (T.stage n).continuous⟩ : C(X, X))) ∧
    CauchySeq (fun n => (⟨(T.stage n).symm, (T.stage n).symm.continuous⟩ : C(X, X))) := by
  constructor
  · apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n, _, h⟩ := T.small ε hε
    refine ⟨n, fun m hm => (ContinuousMap.dist_lt_iff hε).mpr fun x => ?_⟩
    change dist (T.stage m x) (T.stage n x) < ε
    by_cases hx : x ∈ T.tops n
    · exact h _ ((T.stable_image hm x).mpr hx) _ ((T.stable_image le_rfl x).mpr hx)
    · simpa [T.fixed n m hm x hx] using hε
  · apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨n, h, _⟩ := T.small ε hε
    refine ⟨n, fun m hm => (ContinuousMap.dist_lt_iff hε).mpr fun x => ?_⟩
    change dist ((T.stage m).symm x) ((T.stage n).symm x) < ε
    have hi : ∀ l ≥ n, x ∈ T.bases n ↔ (T.stage l).symm x ∈ T.tops n := by
      intro l hl
      simpa using T.stable_image hl ((T.stage l).symm x)
    by_cases hx : x ∈ T.bases n
    · exact h _ ((hi m hm).mp hx) _ ((hi n le_rfl).mp hx)
    have he : (T.stage m).symm x = (T.stage n).symm x := by
      apply (T.stage m).injective
      rw [T.fixed n m hm _ (mt (hi n le_rfl).mpr hx)]
      simp
    simpa [he] using hε

theorem limit [CompactSpace X] :
    ∃ L : X ≃ₜ X, TendstoUniformly (fun n => T.stage n) L atTop ∧
      TendstoUniformly (fun n => (T.stage n).symm) L.symm atTop := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete T.cauchy.1
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete T.cauchy.2
  have h₁ : TendstoUniformly (fun n => T.stage n) f atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hf
  have h₂ : TendstoUniformly (fun n => (T.stage n).symm) g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hg
  have left : Function.LeftInverse g f := by
    intro x
    apply tendsto_nhds_unique (h₂.tendsto_comp g.continuous.continuousAt (h₁.tendsto_at x))
    simp only [Homeomorph.symm_apply_apply]
    exact tendsto_const_nhds
  have right : Function.RightInverse g f := by
    intro x
    apply tendsto_nhds_unique (h₁.tendsto_comp f.continuous.continuousAt (h₂.tendsto_at x))
    simp only [Homeomorph.apply_symm_apply]
    exact tendsto_const_nhds
  exact ⟨⟨⟨f, g, left, right⟩, f.continuous, g.continuous⟩, h₁, h₂⟩

/-- A uniform limit of the inverses gives eventual equality of clopen images. -/
theorem stable_clopen [CompactSpace X] {L : X ≃ₜ X}
    (h : TendstoUniformly (fun n => (T.stage n).symm) L.symm atTop)
    {U : Set X} (hU : IsClopen U) :
    ∀ᶠ n in atTop, T.stage n '' U = L '' U := by
  obtain ⟨δ, hδ, h₁⟩ := hU.1.isCompact.exists_thickening_subset_open hU.2 subset_rfl
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
  rw [Homeomorph.image_eq_preimage_symm, Homeomorph.image_eq_preimage_symm]
  ext x
  exact ⟨fun hx => h₁ (Metric.mem_thickening_iff.mpr ⟨_, hx, hn x⟩),
    fun hx => h₁ (Metric.mem_thickening_iff.mpr ⟨_, hx, (dist_comm _ _).trans_lt (hn x)⟩)⟩

/-- The limit step of Lemma 7. The orbit is the equivalence relation generated
by the forward steps, hence allows both forward and backward steps. -/
theorem minimal_limit [CompactSpace X] (μ : Set X → Q)
    (hμ : ∀ n U, IsClopen U → μ (T.stage n '' U) = μ U) :
    ∃ L : X ≃ₜ X, (∀ U, IsClopen U → μ (L '' U) = μ U) ∧
      ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y} := by
  obtain ⟨L, hf, hg⟩ := T.limit
  refine ⟨L, ?_, ?_⟩
  · intro U hU
    obtain ⟨n, hn⟩ := (T.stable_clopen hg hU).exists
    rw [← hn, hμ n U hU]
  · intro x
    refine Metric.dense_iff.mpr fun y ε hε => ?_
    obtain ⟨n, z, hz, hp⟩ := T.visits x y ε hε
    refine ⟨z, hz, Relation.EqvGen.mono (r := fun a b => a ∉ T.tops n ∧ T.stage n a = b)
      ?_ _ _ hp⟩
    intro a b hab
    apply tendsto_nhds_unique (hf.tendsto_at a)
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm =>
      ((T.fixed n m hm a hab.1).trans hab.2).symm)

end TowerSequence
end Paper2
