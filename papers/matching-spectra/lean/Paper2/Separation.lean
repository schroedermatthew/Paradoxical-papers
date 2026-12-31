import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Indicator

/-!
# Paper 2, Section 2.2. The integer separator in Proposition 2

The constraints are pairs of clopen sets whose probabilities must agree. Compactness
reduces the constraints to a finite list. We separate the resulting finite convex
hull from zero, then scale and round the coefficients with a uniform error bound.
-/

namespace Paper2

variable {V : Type*}

/-- A probability on clopens. Its values on other sets play no role. -/
structure IsClopenProb [TopologicalSpace V] (μ : Set V → ℝ) : Prop where
  nonneg : ∀ E, IsClopen E → 0 ≤ μ E
  univ : μ Set.univ = 1
  add : ∀ E, IsClopen E → ∀ F, IsClopen F → Disjoint E F → μ (E ∪ F) = μ E + μ F

/-- In the graph application, the pairs are clopen sets in color domains and their images. -/
def HasInvariantProb [TopologicalSpace V] (R : Set (Set V × Set V)) : Prop :=
  ∃ μ : Set V → ℝ, IsClopenProb μ ∧ ∀ r ∈ R, μ r.1 = μ r.2

namespace Separation

/-- We can use probabilities on all subsets for the compactness argument.
A solution there would restrict to a solution on clopens, and every convex
combination of point masses is already defined on all subsets. -/
def probabilities (V : Type*) : Set (Set V → ℝ) :=
  Set.Icc 0 1 ∩ {μ | μ Set.univ = 1 ∧
    ∀ E F : Set V, Disjoint E F → μ (E ∪ F) = μ E + μ F}

theorem compact_probabilities : IsCompact (probabilities V) := by
  refine isCompact_Icc.inter_right ?_
  rw [Set.ofPred_and]
  refine (isClosed_eq (continuous_apply Set.univ) continuous_const).inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun E => isClosed_iInter fun F => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply (E ∪ F)) ((continuous_apply E).add (continuous_apply F))

theorem convex_probabilities : Convex ℝ (probabilities V) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨convex_Icc _ _ hμ.1 hν.1 ha hb hab, ?_, fun E F hd => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ.2.1, hν.2.1, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ.2.2 E F hd, hν.2.2 E F hd]
    ring

theorem point_mass (x : V) :
    (fun E : Set V => E.indicator (fun _ => (1 : ℝ)) x) ∈ probabilities V := by
  refine ⟨⟨fun E => ?_, fun E => ?_⟩, ?_, fun E F hd => ?_⟩
  · by_cases h : x ∈ E <;> simp [h]
  · by_cases h : x ∈ E <;> simp [h]
  · simp
  · by_cases hx : x ∈ E
    · have hy : x ∉ F := fun hy => Set.disjoint_left.1 hd hx hy
      simp [hx, hy]
    · by_cases hy : x ∈ F <;> simp [hx, hy]

/-- A finite list already rules out every probability in the compact set. -/
theorem finite_obstruction [TopologicalSpace V] {R : Set (Set V × Set V)}
    (h : ¬HasInvariantProb R) :
    ∃ (n : ℕ) (p : Fin n → Set V × Set V), (∀ i, p i ∈ R) ∧
      ∀ μ ∈ probabilities V, ¬∀ i, μ (p i).1 = μ (p i).2 := by
  classical
  let D : R → Set (Set V → ℝ) := fun r => {μ | μ r.val.1 = μ r.val.2}
  have hD : ∀ r, IsClosed (D r) := fun r =>
    isClosed_eq (continuous_apply r.val.1) (continuous_apply r.val.2)
  have hd : Disjoint (probabilities V) (⋂ r, D r) := by
    refine Set.disjoint_left.2 fun μ hμ hR => h ⟨μ, ?_, fun r hr => Set.mem_iInter.1 hR ⟨r, hr⟩⟩
    exact ⟨fun E _ => hμ.1.1 E, hμ.2.1, fun E _ F _ => hμ.2.2 E F⟩
  obtain ⟨s, hs⟩ := compact_probabilities.elim_finite_subfamily_closed D hD hd
  let e := s.equivFin
  refine ⟨s.card, fun i => (e.symm i).val.val, fun i => (e.symm i).val.property,
    fun μ hμ he => Set.disjoint_left.1 hs hμ (Set.mem_iInter₂.2 fun r hr => ?_)⟩
  have h1 := he (e ⟨r, hr⟩)
  change μ r.val.1 = μ r.val.2
  simpa only [e.symm_apply_apply] using h1

/-- The vector of signed incidences of a vertex in the selected pairs. -/
noncomputable def incidence {n : ℕ} (p : Fin n → Set V × Set V) (x : V) (i : Fin n) : ℤ :=
  (p i).1.indicator (fun _ => (1 : ℤ)) x - (p i).2.indicator (fun _ => (1 : ℤ)) x

theorem finite_incidence [TopologicalSpace V] [CompactSpace V] {n : ℕ}
    {p : Fin n → Set V × Set V} (hp : ∀ i, IsClopen (p i).1 ∧ IsClopen (p i).2) :
    (Set.range fun x => fun i => (incidence p x i : ℝ)).Finite := by
  have hc : Continuous (incidence p) := continuous_pi fun i =>
    ((hp i).1.continuous_indicator continuous_const).sub
      ((hp i).2.continuous_indicator continuous_const)
  have hf := (isCompact_range hc).finite_of_discrete
  exact (hf.image fun v i => (v i : ℝ)).subset fun _ ⟨x, hx⟩ =>
    ⟨incidence p x, Set.mem_range_self x, hx⟩

/-- A convex combination giving zero would solve all the selected equations. -/
theorem zero_not_mem_hull {n : ℕ} {p : Fin n → Set V × Set V}
    (h : ∀ μ ∈ probabilities V, ¬∀ i, μ (p i).1 = μ (p i).2) :
    (0 : Fin n → ℝ) ∉ convexHull ℝ (Set.range fun x => fun i => (incidence p x i : ℝ)) := by
  let D : (Set V → ℝ) → Fin n → ℝ := fun μ i => μ (p i).1 - μ (p i).2
  have hcv : Convex ℝ (D '' probabilities V) := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
    refine ⟨a • μ + b • ν, convex_probabilities hμ hν ha hb hab, ?_⟩
    funext i
    simp only [D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsub : Set.range (fun x => fun i => (incidence p x i : ℝ)) ⊆ D '' probabilities V := by
    rintro _ ⟨x, rfl⟩
    refine ⟨_, point_mass x, ?_⟩
    funext i
    by_cases hx : x ∈ (p i).1 <;> by_cases hy : x ∈ (p i).2 <;> simp [D, incidence, hx, hy]
  intro h0
  obtain ⟨μ, hμ, hD⟩ := convexHull_min hsub hcv h0
  exact h μ hμ fun i => sub_eq_zero.1 (congrFun hD i)

/-- A functional on a finite product is a sum of coordinate functionals. -/
theorem coordinates {n : ℕ} (f : StrongDual ℝ (Fin n → ℝ)) :
    ∃ a : Fin n → ℝ, ∀ v, f v = ∑ i, a i * v i := by
  let e : Fin n → Fin n → ℝ := fun i j => if i = j then 1 else 0
  refine ⟨fun i => f (e i), fun v => ?_⟩
  have hv : ∑ i, v i • e i = v := by
    funext j
    simp [Finset.sum_apply, e]
  calc
    f v = f (∑ i, v i • e i) := congrArg f hv.symm
    _ = ∑ i, f (e i) * v i := by simp [map_sum, mul_comm]

/-- With a uniform positive gap, scaling before rounding loses at most one unit
per coordinate because each incidence lies between minus one and one. -/
theorem round_separator {n : ℕ} (p : Fin n → Set V × Set V) (a : Fin n → ℝ)
    {u : ℝ} (hu : 0 < u) (ha : ∀ x, u < ∑ i, a i * (incidence p x i : ℝ)) :
    ∃ c : Fin n → ℤ, ∀ x, 1 ≤ ∑ i, c i * incidence p x i := by
  let t := ((n : ℝ) + 1) / u
  have ht : 0 < t := by unfold t; positivity
  refine ⟨fun i => ⌊t * a i⌋, fun x => ?_⟩
  have hstep : ∀ i, t * (a i * (incidence p x i : ℝ)) - 1 ≤
      (⌊t * a i⌋ : ℝ) * (incidence p x i : ℝ) := by
    intro i
    have h1 := Int.floor_le (t * a i)
    have h2 := Int.sub_one_lt_floor (t * a i)
    by_cases hx : x ∈ (p i).1 <;> by_cases hy : x ∈ (p i).2 <;>
      simp [incidence, hx, hy] <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hstep i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hlarge := mul_lt_mul_of_pos_left (ha x) ht
  have htu : t * u = (n : ℝ) + 1 := div_mul_cancel₀ _ hu.ne'
  have h1 : 1 ≤ ∑ i, (⌊t * a i⌋ : ℝ) * (incidence p x i : ℝ) := by linarith
  exact_mod_cast h1

end Separation

open Separation in
/-- **Proposition 2, the separation step.** A finite list of allowed pairs has
an integer linear combination of its indicator differences at least one everywhere. -/
theorem exists_separator [TopologicalSpace V] [CompactSpace V] {R : Set (Set V × Set V)}
    (hcl : ∀ r ∈ R, IsClopen r.1 ∧ IsClopen r.2) (h : ¬HasInvariantProb R) :
    ∃ (n : ℕ) (p : Fin n → Set V × Set V) (c : Fin n → ℤ), (∀ i, p i ∈ R) ∧
      ∀ x : V, 1 ≤ ∑ i, c i * ((p i).1.indicator (fun _ => (1 : ℤ)) x -
        (p i).2.indicator (fun _ => (1 : ℤ)) x) := by
  obtain ⟨n, p, hp, hnone⟩ := finite_obstruction h
  have hf := finite_incidence (p := p) fun i => hcl _ (hp i)
  obtain ⟨f, u, hu, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (hf.isClosed_convexHull ℝ) (zero_not_mem_hull hnone)
  rw [map_zero] at hu
  obtain ⟨a, ha⟩ := coordinates f
  obtain ⟨c, hc⟩ := round_separator p a hu fun x => by
    rw [← ha]
    exact hsep _ (subset_convexHull ℝ _ (Set.mem_range_self x))
  exact ⟨n, p, c, hp, hc⟩

end Paper2
