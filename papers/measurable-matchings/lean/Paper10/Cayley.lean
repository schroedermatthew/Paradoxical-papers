import Paper10.Laplacian
import Paper10.Transitive
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Paper 10: graphs of free actions (Section 9)

`Γ` is a group with a finite symmetric set `S` of generators that does not contain the identity. It acts on a standard probability space by
measure-preserving Borel maps, and only the identity has fixed points. `actionGraph S` joins every point to its images under the generators.
Its components are copies of the Cayley graph of `Γ` (`cayleyIso`). If `Γ` is infinite and the graph has a spectral gap, then a Borel
matching covers almost every vertex (`action_matching`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] {S : Finset Γ} {x y : X}

/-- The graph that joins every point to its images under the elements of `S`. -/
def actionGraph (S : Finset Γ) (X : Type*) [MulAction Γ X] : SimpleGraph X := SimpleGraph.fromRel fun x y => ∃ s ∈ S, s • x = y

/-- The conditions on the set of generators. -/
structure IsGenerating (S : Finset Γ) : Prop where
  one_notMem : (1 : Γ) ∉ S
  inv_mem : ∀ s ∈ S, s⁻¹ ∈ S
  closure : Subgroup.closure (S : Set Γ) = ⊤

/-- Only the identity has fixed points. -/
def FreeAction (Γ X : Type*) [Group Γ] [MulAction Γ X] : Prop := ∀ g : Γ, g ≠ 1 → ∀ x : X, g • x ≠ x

theorem FreeAction.inj (h : FreeAction Γ X) {g g' : Γ} (hg : g • x = g' • x) : g = g' := by
  by_contra hne
  refine h (g'⁻¹ * g) (fun h' => hne ?_) x (by rw [mul_smul, hg, inv_smul_smul])
  rw [inv_mul_eq_one] at h'; exact h'.symm

theorem actionGraph_adj (hS : IsGenerating S) (h : FreeAction Γ X) : (actionGraph S X).Adj x y ↔ ∃ s ∈ S, s • x = y := by
  rw [actionGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h1 | ⟨s, hs, rfl⟩⟩
    · exact h1
    · exact ⟨s⁻¹, hS.inv_mem s hs, inv_smul_smul s y⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun h' => h s (fun h1 => hS.one_notMem (h1 ▸ hs)) x h'.symm, .inl ⟨s, hs, rfl⟩⟩

theorem actionGraph_neighborSet (hS : IsGenerating S) (h : FreeAction Γ X) (x : X) :
    (actionGraph S X).neighborSet x = (fun s : Γ => s • x) '' S := by
  ext y; exact actionGraph_adj hS h

theorem actionGraph_finite (hS : IsGenerating S) (h : FreeAction Γ X) (x : X) : ((actionGraph S X).neighborSet x).Finite := by
  rw [actionGraph_neighborSet hS h]; exact S.finite_toSet.image _

/-- The degree is the number of generators. -/
theorem actionGraph_deg (hS : IsGenerating S) (h : FreeAction Γ X) (x : X) : deg (actionGraph S X) x = S.card := by
  rw [deg, actionGraph_neighborSet hS h, ncard_image_of_injective _ fun _ _ => h.inj, ncard_coe_finset]

/-- The components are the orbits. -/
theorem actionGraph_reachable (hS : IsGenerating S) (h : FreeAction Γ X) : (actionGraph S X).Reachable x y ↔ ∃ g : Γ, g • x = y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨1, one_smul Γ _⟩
    | cons e _ ih =>
      obtain ⟨s, -, h1⟩ := (actionGraph_adj hS h).1 e
      obtain ⟨g, h2⟩ := ih
      exact ⟨g * s, by rw [mul_smul, h1, h2]⟩
  · rintro ⟨g, rfl⟩
    have hg : g ∈ Subgroup.closure (S : Set Γ) := hS.closure ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction generalizing x with
    | mem s hs => exact ((actionGraph_adj hS h).2 ⟨s, hs, rfl⟩).reachable
    | one => rw [one_smul]
    | mul a b _ _ iha ihb => rw [mul_smul]; exact ihb.trans iha
    | inv a _ iha =>
      have h1 := iha (x := a⁻¹ • x)
      rw [smul_inv_smul] at h1; exact h1.symm

/-- **The components are copies of the Cayley graph.** The map `g ↦ g⁻¹ • x` is an isomorphism from the Cayley graph of `Γ` onto the
component of `x`. -/
noncomputable def cayleyIso (hS : IsGenerating S) (h : FreeAction Γ X) (x : X) :
    SimpleGraph.mulCayley (S : Set Γ) ≃g ((actionGraph S X).connectedComponentMk x).toSimpleGraph where
  toEquiv := Equiv.ofBijective
    (fun g => ⟨g⁻¹ • x, SimpleGraph.ConnectedComponent.sound ((actionGraph_reachable hS h).2 ⟨g, smul_inv_smul g x⟩)⟩) (by
      constructor
      · intro g g' hg
        exact inv_injective (h.inj (Subtype.ext_iff.1 hg))
      · rintro ⟨y, hy⟩
        obtain ⟨g, hg⟩ := (actionGraph_reachable hS h).1 (SimpleGraph.ConnectedComponent.exact hy)
        exact ⟨g, Subtype.ext (show g⁻¹ • x = y by rw [← hg, inv_smul_smul])⟩)
  map_rel_iff' := by
    intro g g'
    change (actionGraph S X).Adj (g⁻¹ • x) (g'⁻¹ • x) ↔ _
    rw [actionGraph_adj hS h, SimpleGraph.mulCayley_adj']
    constructor
    · rintro ⟨s, hs, h1⟩
      rw [← mul_smul] at h1
      have h2 : g' = g * s⁻¹ := by rw [← inv_inj, ← h.inj h1]; group
      refine ⟨fun h3 => hS.one_notMem ?_, s⁻¹, hS.inv_mem s hs, .inl h2.symm⟩
      rw [h3] at h2
      have h4 : s = 1 := by simpa using h2
      exact h4 ▸ hs
    · rintro ⟨-, s, hs, h1 | h1⟩
      · exact ⟨s⁻¹, hS.inv_mem s hs, by rw [← mul_smul, ← h1, mul_inv_rev]⟩
      · exact ⟨s, hs, by rw [← mul_smul, h1, mul_inv_rev, mul_inv_cancel_left]⟩

/-- The components are infinite and have transitive automorphism groups. -/
theorem actionGraph_components [Infinite Γ] (hS : IsGenerating S) (h : FreeAction Γ X) (c : (actionGraph S X).ConnectedComponent) :
    Infinite c ∧ ∀ u v : c, ∃ φ : c.toSimpleGraph ≃g c.toSimpleGraph, φ u = v := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    set e := cayleyIso hS h x
    refine ⟨Infinite.of_injective e e.injective, fun u v => ?_⟩
    -- left translations are automorphisms of the Cayley graph
    let τ : Γ → (SimpleGraph.mulCayley (S : Set Γ) ≃g SimpleGraph.mulCayley (S : Set Γ)) := fun a =>
      ⟨Equiv.mulLeft a, by
        intro g g'
        simp only [SimpleGraph.mulCayley_adj', Equiv.coe_mulLeft, ne_eq, mul_right_inj, mul_assoc]⟩
    refine ⟨(e.symm.trans (τ (e.symm v * (e.symm u)⁻¹))).trans e, ?_⟩
    change e (e.symm v * (e.symm u)⁻¹ * e.symm u) = v
    rw [inv_mul_cancel_right, e.apply_symm_apply]

variable [MeasurableSpace X] {μ : Measure X}

/-- The graph is given by countably many measure-preserving maps. -/
theorem actionGraph_isGivenBy [Nontrivial Γ] (hS : IsGenerating S) (h : FreeAction Γ X)
    (hm : ∀ g : Γ, Measurable fun x : X => g • x) (hμ : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) :
    ∃ f, IsGivenBy (actionGraph S X) μ f := by
  have hne : Nonempty S := by
    by_contra h1
    have h2 : S = ∅ := Finset.eq_empty_of_forall_notMem fun s hs => h1 ⟨s, hs⟩
    have h3 := hS.closure
    rw [h2, Finset.coe_empty, Subgroup.closure_empty] at h3
    exact bot_ne_top h3
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  let e : Γ → X ≃ᵐ X := fun g => ⟨MulAction.toPerm g, hm g, hm g⁻¹⟩
  refine ⟨fun i => (e (f i)).toEquiv.toPartialEquiv, fun i => isPartialIso_of_equiv (e (f i)) (hμ _), fun x y => ?_⟩
  constructor
  · intro e'
    obtain ⟨s, hs, h1⟩ := (actionGraph_adj hS h).1 e'
    obtain ⟨i, hi⟩ := hf ⟨s, hs⟩
    exact ⟨i, .inl ⟨mem_univ _, by change (f i : Γ) • x = y; rw [hi]; exact h1⟩⟩
  · rintro ⟨i, ⟨-, h1⟩ | ⟨-, h1⟩⟩
    · exact (actionGraph_adj hS h).2 ⟨f i, (f i).2, h1⟩
    · exact ((actionGraph_adj hS h).2 ⟨f i, (f i).2, h1⟩).symm

/-- **Free actions.** If `Γ` is infinite, acts freely and preserves the measure, and the graph has a spectral gap, then a Borel matching
covers almost every vertex. -/
theorem action_matching [StandardBorelSpace X] [IsProbabilityMeasure μ] [Infinite Γ] (hS : IsGenerating S) (h : FreeAction Γ X)
    (hm : ∀ g : Γ, Measurable fun x : X => g • x) (hμ : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : SpectralGap μ (actionGraph S X) c₀) :
    ∃ m : X → X, IsMatching (actionGraph S X) m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  obtain ⟨f, hG⟩ := actionGraph_isGivenBy (μ := μ) hS h hm hμ
  have hfin := actionGraph_finite (X := X) hS h
  have hreg := actionGraph_deg (X := X) hS h
  have hcard : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra h1
    have h3 := hS.closure
    rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.coe_empty, Subgroup.closure_empty] at h3
    exact bot_ne_top h3
  exact transitive_matching hG hfin hcard hreg hc₀ (expands_of_gap (hG.isGraph hfin) hreg hc₀.le hgap) (actionGraph_components hS h)

end Paper10
