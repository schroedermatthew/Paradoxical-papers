import Paper10.Cuts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-!
# Paper 10: replacing vertices by finite graphs (Sections 10.4 and 10.5)

Every vertex of a `d`-regular graph `G` is replaced by a copy of a finite graph `H` with `d` ports. A labeling `ℓ` gives the neighbors `y` of
a vertex `x` different labels `ℓ x y`, and an edge `x y` of `G` joins the port `ℓ x y` of the copy at `x` to the port `ℓ y x` of the copy at
`y`. The new space is the product of `X` with the finite set `V` of positions, with the uniform measure on `V`. The new graph is again given
by countably many Borel isomorphisms that preserve the measure (`isGraph_replace`, `exists_isGivenBy`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

/-- A Borel graph inside a relation is given by countably many Borel isomorphisms that preserve the measure. -/
theorem MPRel.IsGraph.exists_isGivenBy {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X}
    (hG : R.IsGraph G) : ∃ h, IsGivenBy G μ h := by
  refine ⟨fun n => (R.map n).restr {x | G.Adj x (R.tot n x)}, fun n => (R.iso n).restr ?_, fun x y => ?_⟩
  · exact (hG.measurable.comp (measurable_id.prodMk (R.measurable_tot n))).setOf
  · have key : ∀ x y, G.Adj x y ↔ ∃ n, x ∈ ((R.map n).restr {x | G.Adj x (R.tot n x)}).source ∧
        (R.map n).restr {x | G.Adj x (R.tot n x)} x = y := by
      intro x y
      constructor
      · intro e
        obtain ⟨n, h1, h2⟩ := R.rel_iff.1 (hG.rel e)
        refine ⟨n, ?_, by rw [PartialEquiv.restr_coe, ← R.tot_eq h1, h2]⟩
        rw [PartialEquiv.restr_source]; exact ⟨h1, by rw [mem_ofPred_eq, h2]; exact e⟩
      · rintro ⟨n, h1, h2⟩
        rw [PartialEquiv.restr_source] at h1
        rw [PartialEquiv.restr_coe, ← R.tot_eq h1.1] at h2
        rw [← h2]; exact h1.2
    constructor
    · intro e
      obtain ⟨n, hn⟩ := (key x y).1 e
      exact ⟨n, .inl hn⟩
    · rintro ⟨n, hn | hn⟩
      · exact (key x y).2 ⟨n, hn⟩
      · exact ((key y x).2 ⟨n, hn⟩).symm

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}

section Uniform

variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

variable (V) in
/-- The uniform probability measure on a finite set. -/
noncomputable def uniform : Measure V := (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count

theorem uniform_singleton (u : V) : uniform V {u} = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [uniform, _root_.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

instance [Nonempty V] : IsProbabilityMeasure (uniform V) := ⟨by
  rw [uniform, _root_.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

variable (V μ) in
/-- The product of `μ` with the uniform measure. -/
noncomputable def fiberMeasure : Measure (X × V) := μ.prod (uniform V)

instance [Nonempty V] [IsProbabilityMeasure μ] : IsProbabilityMeasure (fiberMeasure V μ) := by rw [fiberMeasure]; infer_instance

/-- The measure of a set in one level. -/
theorem fiberMeasure_level [IsFiniteMeasure μ] (B : Set X) (u : V) :
    fiberMeasure V μ (B ×ˢ {u}) = (Fintype.card V : ℝ≥0∞)⁻¹ * μ B := by
  by_cases hV : Nonempty V
  · rw [fiberMeasure, Measure.prod_prod, uniform_singleton, mul_comm]
  · exact absurd ⟨u⟩ hV

end Uniform

/-- One map of the product relation: from the level `u` to the level `v`. -/
def levelMap (e : PartialEquiv X X) (u v : V) : PartialEquiv (X × V) (X × V) where
  toFun p := (e p.1, v)
  invFun p := (e.symm p.1, u)
  source := {p | p.1 ∈ e.source ∧ p.2 = u}
  target := {p | p.1 ∈ e.target ∧ p.2 = v}
  map_source' _ h := ⟨e.map_source h.1, rfl⟩
  map_target' _ h := ⟨e.map_target h.1, rfl⟩
  left_inv' _ h := Prod.ext (e.left_inv h.1) h.2.symm
  right_inv' _ h := Prod.ext (e.right_inv h.1) h.2.symm

variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [IsFiniteMeasure μ]

theorem isPartialIso_levelMap {e : PartialEquiv X X} (he : IsPartialIso μ e) (u v : V) : IsPartialIso (fiberMeasure V μ) (levelMap e u v) := by
  have hsrc : (levelMap e u v).source = e.source ×ˢ {u} := by ext p; exact Iff.rfl
  -- a set in the source is a product
  have hB : ∀ B ⊆ (levelMap e u v).source, B = {x | (x, u) ∈ B} ×ˢ {u} := by
    intro B hB
    ext ⟨x, s⟩
    constructor
    · intro h
      have h1 : s = u := (hB h).2
      exact ⟨by rw [← h1]; exact h, h1⟩
    · rintro ⟨h1, h2⟩
      have h3 : s = u := h2
      rw [h3]; exact h1
  have hsec : ∀ {B : Set (X × V)}, MeasurableSet B → MeasurableSet {x | (x, u) ∈ B} := fun h => measurable_prodMk_right h
  have hsub : ∀ B ⊆ (levelMap e u v).source, {x | (x, u) ∈ B} ⊆ e.source := fun B hB x hx => (hB hx).1
  have himg : ∀ B ⊆ (levelMap e u v).source, levelMap e u v '' B = (e '' {x | (x, u) ∈ B}) ×ˢ {v} := by
    intro B hB'
    ext ⟨y, s⟩
    constructor
    · rintro ⟨⟨x, s'⟩, h1, h2⟩
      have h3 : s' = u := (hB' h1).2
      subst h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨⟨x, h1, rfl⟩, rfl⟩
    · rintro ⟨⟨x, h1, rfl⟩, h2⟩
      have h3 : s = v := h2
      exact ⟨(x, u), h1, by rw [h3]; rfl⟩
  refine ⟨?_, fun B hBm => ?_, fun B hB' hBm => ?_, fun B hB' hBm => ?_⟩
  · rw [hsrc]; exact he.source.prod (measurableSet_singleton u)
  · have h1 : (levelMap e u v).source ∩ levelMap e u v ⁻¹' B = (e.source ∩ e ⁻¹' {y | (y, v) ∈ B}) ×ˢ {u} := by
      ext ⟨x, s⟩
      simp only [hsrc, mem_inter_iff, mem_prod, mem_singleton_iff, mem_preimage]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [h1]
    exact (he.preimage _ (measurable_prodMk_right hBm)).prod (measurableSet_singleton u)
  · rw [himg B hB']
    exact (he.image _ (hsub B hB') (hsec hBm)).prod (measurableSet_singleton v)
  · rw [himg B hB', fiberMeasure_level, he.measure_image _ (hsub B hB') (hsec hBm)]
    conv_rhs => rw [hB B hB', fiberMeasure_level]

variable (V) in
/-- The relation on the product: the first coordinates are related. -/
noncomputable def MPRel.fiber [Nonempty V] (R : MPRel μ) : MPRel (fiberMeasure V μ) := by
  classical
  exact
    { r := fun p q => R.r p.1 q.1
      equiv := ⟨fun p => R.refl p.1, fun h => R.equiv.symm h, fun h h' => R.equiv.trans h h'⟩
      map := fun n =>
        let k := (exists_surjective_nat (ℕ × V × V)).choose n
        levelMap (R.map k.1) k.2.1 k.2.2
      iso := fun n => isPartialIso_levelMap (R.iso _) _ _
      iff := by
        intro p q
        have hs := (exists_surjective_nat (ℕ × V × V)).choose_spec
        rw [R.iff]
        constructor
        · rintro ⟨n, h1, h2⟩
          obtain ⟨k, hk⟩ := hs (n, p.2, q.2)
          refine ⟨k, ?_, ?_⟩
          · simp only [hk]; exact ⟨h1, rfl⟩
          · simp only [hk]; exact Prod.ext h2 rfl
        · rintro ⟨k, h1, h2⟩
          exact ⟨_, h1.1, congrArg Prod.fst h2⟩ }

/-- A labeling of the edges at every vertex by `0, …, d - 1`. -/
structure IsLabeling {d : ℕ} (G : SimpleGraph X) (ℓ : X → X → Fin d) : Prop where
  measurable : Measurable fun q : X × X => ℓ q.1 q.2
  bijOn : ∀ x, BijOn (ℓ x) (G.neighborSet x) univ

/-- Different neighbors have different labels. -/
theorem IsLabeling.injOn {d : ℕ} {G : SimpleGraph X} {ℓ : X → X → Fin d} (hℓ : IsLabeling G ℓ) {x y z : X} (hy : G.Adj x y)
    (hz : G.Adj x z) (h : ℓ x y = ℓ x z) : y = z := (hℓ.bijOn x).injOn hy hz h

/-- The graph in which every vertex of `G` is replaced by a copy of `H`. The edge `x y` joins the port `ℓ x y` at `x` to the port `ℓ y x` at
`y`. -/
def replace {d : ℕ} (G : SimpleGraph X) (ℓ : X → X → Fin d) (H : SimpleGraph V) (port : Fin d → V) : SimpleGraph (X × V) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = port (ℓ p.1 q.1) ∧ q.2 = port (ℓ q.1 p.1))
  symm := ⟨fun _ _ h => h.elim (fun h => .inl ⟨h.1.symm, h.2.symm⟩) fun h => .inr ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => H.loopless.irrefl _ h.2) fun h => G.loopless.irrefl _ h.1⟩

variable {R : MPRel μ} {d : ℕ} {G : SimpleGraph X} {ℓ : X → X → Fin d} {H : SimpleGraph V} {port : Fin d → V}

theorem isGraph_replace [Nonempty V] [MeasurableEq X] (hG : R.IsGraph G) (hℓ : IsLabeling G ℓ) :
    (R.fiber V).IsGraph (replace G ℓ H port) where
  measurable := by
    have m1 : Measurable fun q : (X × V) × (X × V) => (q.1.1, q.2.1) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have m2 : Measurable fun q : (X × V) × (X × V) => (q.1.2, q.2.2) :=
      (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    have h1 : Measurable fun q : (X × V) × (X × V) => q.1.1 = q.2.1 := (measurable_fst.comp m1).eq (measurable_snd.comp m1)
    have h2 : Measurable fun q : (X × V) × (X × V) => H.Adj q.1.2 q.2.2 := (Measurable.of_discrete (f := fun s : V × V => H.Adj s.1 s.2)).comp m2
    have h3 : Measurable fun q : (X × V) × (X × V) => q.1.2 = port (ℓ q.1.1 q.2.1) :=
      (measurable_fst.comp m2).eq ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp m1))
    have h4 : Measurable fun q : (X × V) × (X × V) => q.2.2 = port (ℓ q.2.1 q.1.1) :=
      (measurable_snd.comp m2).eq ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp (_root_.measurable_swap.comp m1)))
    exact (h1.and h2).or ((hG.measurable.comp m1).and (h3.and h4))
  rel h := h.elim (fun h => by change R.r _ _; rw [h.1]; exact R.refl _) fun h => hG.rel h.1
  finite p := by
    refine (((finite_singleton p.1).union (hG.finite p.1)).prod (Set.finite_univ (α := V))).subset fun q hq => ?_
    exact ⟨hq.elim (fun h => .inl h.1.symm) fun h => .inr h.1, mem_univ _⟩

end Paper10
