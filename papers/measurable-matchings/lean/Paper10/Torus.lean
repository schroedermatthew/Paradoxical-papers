import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Paper 10: an action of the free group on the torus (example)

The automorphisms of `ℤ²` act on the torus `(ℝ / ℤ)²`. The two automorphisms `(x, y) ↦ (x + 2 y, y)` and `(x, y) ↦ (x, y + 2 x)` generate a
free group, by the ping-pong lemma (`rho_injective`). So we obtain an action of the free group `F₂` with two generators on the torus. It
preserves Haar measure, and almost every point is free (`measure_not_free`).
-/

namespace Paper10

open MeasureTheory Set Function

/-- The circle with Haar measure of total mass one. -/
noncomputable abbrev circleSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

attribute [local instance] circleSpace

theorem circle_isAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

theorem circle_isProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

attribute [local instance] circle_isAddHaar circle_isProbability

/-- The lattice `ℤ²`. -/
abbrev Lat : Type := Fin 2 → ℤ

/-- The torus. -/
abbrev Torus : Type := UnitAddTorus (Fin 2)

section Pairing

/-- The pairing of the lattice and the torus. -/
noncomputable def pair (n : Lat) (p : Torus) : UnitAddCircle := ∑ i, n i • p i

theorem pair_add (n n' : Lat) (p : Torus) : pair (n + n') p = pair n p + pair n' p := by
  simp only [pair, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem pair_add_right (n : Lat) (p q : Torus) : pair n (p + q) = pair n p + pair n q := by
  simp only [pair, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem pair_zero (p : Torus) : pair 0 p = 0 := by simp [pair]

theorem pair_smul (k : ℤ) (n : Lat) (p : Torus) : pair (k • n) p = k • pair n p := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem pair_sum {ι : Type*} (s : Finset ι) (n : ι → Lat) (p : Torus) : pair (∑ i ∈ s, n i) p = ∑ i ∈ s, pair (n i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add, ih]

theorem pair_single (i : Fin 2) (p : Torus) : pair (Pi.single i 1) p = p i := by
  rw [pair, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem mFourier_eq (n : Lat) (p : Torus) : UnitAddTorus.mFourier n p = (AddCircle.toCircle (pair n p) : ℂ) := by
  change ∏ i, (AddCircle.toCircle (n i • p i) : ℂ) = _
  rw [pair, Fin.prod_univ_two, Fin.sum_univ_two, AddCircle.toCircle_add, Circle.coe_mul]

end Pairing

/-- An automorphism `g` of the lattice acts on the torus. The action is dual to the action on the characters: `⟨n, g p⟩ = ⟨g⁻¹ n, p⟩`. -/
noncomputable def act (g : Lat ≃ₗ[ℤ] Lat) (p : Torus) : Torus := fun i => pair (g⁻¹ (Pi.single i 1)) p

theorem pair_act (g : Lat ≃ₗ[ℤ] Lat) (n : Lat) (p : Torus) : pair n (act g p) = pair (g⁻¹ n) p := by
  have h1 : n = ∑ i, n i • (Pi.single i 1 : Lat) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h1, map_sum, pair_sum]
  rw [pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pair_smul]; rfl

theorem act_one (p : Torus) : act 1 p = p := by
  funext i
  change pair ((1 : Lat ≃ₗ[ℤ] Lat)⁻¹ (Pi.single i 1)) p = p i
  rw [inv_one]; exact pair_single i p

theorem act_mul (g g' : Lat ≃ₗ[ℤ] Lat) (p : Torus) : act (g * g') p = act g (act g' p) := by
  funext i
  change pair ((g * g')⁻¹ (Pi.single i 1)) p = pair (g⁻¹ (Pi.single i 1)) (act g' p)
  rw [pair_act, mul_inv_rev]; rfl

section Shears

/-- The map `(x, y) ↦ (x + 2 y, y)`. -/
def shearX : Lat ≃ₗ[ℤ] Lat where
  toFun v := ![v 0 + 2 * v 1, v 1]
  invFun v := ![v 0 - 2 * v 1, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' k v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The map `(x, y) ↦ (x, y + 2 x)`. -/
def shearY : Lat ≃ₗ[ℤ] Lat where
  toFun v := ![v 0, v 1 + 2 * v 0]
  invFun v := ![v 0, v 1 - 2 * v 0]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' k v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

theorem shearX_apply (v : Lat) : shearX v = ![v 0 + 2 * v 1, v 1] := rfl
theorem shearX_inv_apply (v : Lat) : shearX⁻¹ v = ![v 0 - 2 * v 1, v 1] := rfl
theorem shearY_apply (v : Lat) : shearY v = ![v 0, v 1 + 2 * v 0] := rfl
theorem shearY_inv_apply (v : Lat) : shearY⁻¹ v = ![v 0, v 1 - 2 * v 0] := rfl

/-- The homomorphism from the free group with two generators to the automorphisms of the lattice. -/
def rho : FreeGroup (Fin 2) →* (Lat ≃ₗ[ℤ] Lat) := FreeGroup.lift ![shearX, shearY]

/-- The nonzero vectors, where the two maps play ping-pong. -/
local instance nonzeroAction : MulAction (Lat ≃ₗ[ℤ] Lat) {v : Lat // v ≠ 0} where
  smul g v := ⟨g v, fun h => v.2 ((LinearEquiv.map_eq_zero_iff g).1 h)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem ne_zero_iff (v : {v : Lat // v ≠ 0}) : 0 < (v : Lat) 0 ^ 2 + (v : Lat) 1 ^ 2 := by
  by_contra h
  have h0 : (v : Lat) 0 = 0 := by nlinarith [sq_nonneg ((v : Lat) 0), sq_nonneg ((v : Lat) 1)]
  have h1 : (v : Lat) 1 = 0 := by nlinarith [sq_nonneg ((v : Lat) 0), sq_nonneg ((v : Lat) 1)]
  exact v.2 (by ext i; fin_cases i; exacts [h0, h1])

/-- **The two maps generate a free group.** The nonzero vectors `(x, y)` are divided into four sets by the comparison of `x y` with `y²`, `0` and
`-y²`. -/
theorem rho_injective : Injective rho := by
  let P : Fin 2 → Set {v : Lat // v ≠ 0} := ![{v | v.1 1 ^ 2 ≤ v.1 0 * v.1 1}, {v | 0 ≤ v.1 0 * v.1 1 ∧ v.1 0 * v.1 1 < v.1 1 ^ 2}]
  let N : Fin 2 → Set {v : Lat // v ≠ 0} := ![{v | v.1 0 * v.1 1 < -v.1 1 ^ 2}, {v | -v.1 1 ^ 2 ≤ v.1 0 * v.1 1 ∧ v.1 0 * v.1 1 < 0}]
  refine FreeGroup.injective_lift_of_ping_pong ![shearX, shearY] P N ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨⟨![1, 1], fun h => by simpa using congrFun h 0⟩, by simp [P]⟩
    · exact ⟨⟨![0, 1], fun h => by simpa using congrFun h 1⟩, by simp [P]⟩
  · intro i j hij
    rw [onFun, Set.disjoint_left]
    intro v h1 h2
    fin_cases i <;> fin_cases j <;> simp only [P] at h1 h2 <;> try exact hij rfl
    · exact absurd h2.2 (not_lt.2 h1)
    · exact absurd h1.2 (not_lt.2 h2)
  · intro i j hij
    rw [onFun, Set.disjoint_left]
    intro v h1 h2
    fin_cases i <;> fin_cases j <;> simp only [N] at h1 h2 <;> try exact hij rfl
    · exact absurd h1 (not_lt.2 h2.1)
    · exact absurd h2 (not_lt.2 h1.1)
  · intro i j
    rw [Set.disjoint_left]
    intro v h1 h2
    have h3 := sq_nonneg (v.1 1)
    fin_cases i <;> fin_cases j <;> simp only [P, N] at h1 h2
    · change v.1 1 ^ 2 ≤ v.1 0 * v.1 1 at h1; change v.1 0 * v.1 1 < -v.1 1 ^ 2 at h2; linarith
    · change v.1 1 ^ 2 ≤ v.1 0 * v.1 1 at h1; have := h2.2; linarith
    · change v.1 0 * v.1 1 < -v.1 1 ^ 2 at h2; have := h1.1; linarith
    · have := h1.1; have := h2.2; linarith
  · intro i
    rintro _ ⟨v, hv, rfl⟩
    have h0 := ne_zero_iff v
    set x := v.1 0 with hx
    set y := v.1 1 with hy
    fin_cases i
    · have h1 : -y ^ 2 ≤ x * y := not_lt.1 hv
      change y ^ 2 ≤ (x + 2 * y) * y
      nlinarith
    · have h1 : ¬(-y ^ 2 ≤ x * y ∧ x * y < 0) := hv
      change 0 ≤ x * (y + 2 * x) ∧ x * (y + 2 * x) < (y + 2 * x) ^ 2
      by_cases h2 : 0 ≤ x * y
      · constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · have h3 : x * y < -y ^ 2 := by by_contra h3; exact h1 ⟨not_lt.1 h3, not_le.1 h2⟩
        have h4 : 0 < x ^ 2 + x * y := by nlinarith [sq_nonneg (x + y)]
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x + y)]
  · intro i
    rintro _ ⟨v, hv, rfl⟩
    have h0 := ne_zero_iff v
    set x := v.1 0 with hx
    set y := v.1 1 with hy
    fin_cases i
    · have h1 : x * y < y ^ 2 := not_le.1 hv
      change (x - 2 * y) * y < -y ^ 2
      nlinarith
    · have h1 : ¬(0 ≤ x * y ∧ x * y < y ^ 2) := hv
      change -(y - 2 * x) ^ 2 ≤ x * (y - 2 * x) ∧ x * (y - 2 * x) < 0
      by_cases h2 : x * y < 0
      · constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · have h3 : y ^ 2 ≤ x * y := by by_contra h3; exact h1 ⟨not_lt.1 h2, not_le.1 h3⟩
        have h4 : 0 ≤ x ^ 2 - x * y := by nlinarith [sq_nonneg (x - y)]
        have h5 : 0 < x ^ 2 := by
          rcases eq_or_ne x 0 with h | h
          · rw [h] at h3 h0 ⊢; nlinarith
          · positivity
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - y)]

end Shears

section Action

noncomputable instance : MulAction (FreeGroup (Fin 2)) Torus where
  smul g p := act (rho g) p
  one_smul p := by change act (rho 1) p = p; rw [map_one, act_one]
  mul_smul g g' p := by change act (rho (g * g')) p = act (rho g) (act (rho g') p); rw [map_mul, act_mul]

theorem smul_eq (g : FreeGroup (Fin 2)) (p : Torus) : g • p = act (rho g) p := rfl

theorem pair_smul_torus (g : FreeGroup (Fin 2)) (n : Lat) (p : Torus) : pair n (g • p) = pair ((rho g)⁻¹ n) p := pair_act _ _ _

/-- The pairing with a lattice point as a homomorphism from the torus to the circle. -/
noncomputable def pairHom (n : Lat) : Torus →+ UnitAddCircle where
  toFun p := pair n p
  map_zero' := by simp [pair]
  map_add' p q := pair_add_right n p q

theorem continuous_pair (n : Lat) : Continuous (pair n) := by unfold pair; fun_prop

theorem continuous_smul_torus (g : FreeGroup (Fin 2)) : Continuous fun p : Torus => g • p :=
  continuous_pi fun _ => continuous_pair _

/-- The action preserves Haar measure, because every element acts by a continuous automorphism of a compact group. -/
theorem measurePreserving_torus (g : FreeGroup (Fin 2)) : MeasurePreserving (fun p : Torus => g • p) volume volume := by
  let φ : Torus →+ Torus :=
    { toFun := fun p => g • p
      map_zero' := by funext i; exact (pairHom _).map_zero
      map_add' := fun p q => by funext i; exact (pairHom _).map_add p q }
  exact AddMonoidHom.measurePreserving (f := φ) (continuous_smul_torus g) (fun p => ⟨g⁻¹ • p, smul_inv_smul g p⟩) (by simp)

/-- The pairing with a nonzero lattice point preserves Haar measure. -/
theorem measurePreserving_pair {n : Lat} (hn : n ≠ 0) : MeasurePreserving (pair n) (volume : Measure Torus) volume := by
  refine AddMonoidHom.measurePreserving (f := pairHom n) (continuous_pair n) (fun t => ?_) (by simp)
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by by_contra! h; exact hn (funext h)
  -- divide by a nonzero coordinate
  obtain ⟨s, hs⟩ : ∃ s : UnitAddCircle, n i • s = t := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨((a / n i : ℝ) : UnitAddCircle), ?_⟩
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hi)]
  refine ⟨Pi.single i s, ?_⟩
  change ∑ j, n j • (Pi.single i s : Torus) j = t
  rw [Finset.sum_eq_single i, Pi.single_eq_same, hs]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Almost every point is free.** A fixed point of `g ≠ 1` is orthogonal to a nonzero lattice point. -/
theorem measure_not_free : volume {p : Torus | ∀ g : FreeGroup (Fin 2), g ≠ 1 → g • p ≠ p}ᶜ = 0 := by
  have h1 : {p : Torus | ∀ g : FreeGroup (Fin 2), g ≠ 1 → g • p ≠ p}ᶜ ⊆ ⋃ n : Lat, ⋃ _ : n ≠ 0, pair n ⁻¹' {0} := by
    intro p hp
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨g, hg, hp⟩ := hp
    obtain ⟨n, hn⟩ : ∃ n, (rho g)⁻¹ n ≠ n := by
      by_contra! h
      refine hg (rho_injective ?_)
      rw [map_one, ← inv_eq_one]
      exact LinearEquiv.ext h
    refine mem_iUnion₂.2 ⟨(rho g)⁻¹ n - n, sub_ne_zero.2 hn, ?_⟩
    have h2 := pair_smul_torus g n p
    rw [hp] at h2
    have h3 := pair_add ((rho g)⁻¹ n - n) n p
    rw [sub_add_cancel, ← h2] at h3
    change pair ((rho g)⁻¹ n - n) p = 0
    simpa using h3
  refine measure_mono_null h1 (measure_iUnion_null fun n => measure_iUnion_null fun hn => ?_)
  rw [(measurePreserving_pair hn).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact measure_singleton _

end Action

end Paper10
