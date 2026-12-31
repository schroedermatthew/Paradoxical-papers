import Paper11.BlockWeights
import Paper11.DBases
import Paper11.LemmaSix
import Paper11.PropSeven
import Paper11.Routes
import Paper11.StarCharges

/-!
# Paper 11: numbered statements that are proved in several parts, and some values in the text

* Lemma 6 (Section 5), Lemma 10 (Section 6.4), Lemma 15 (Section 10.1).
* The total mass in Proposition 7.
* The numbers in Figures 2 and 3, the case `q = d` in Section 9.1, and the remark after Lemma 18.
-/

namespace Paper11

open Set Function Filter Topology Paper3

/-! ### Lemma 6 -/

/-- **Lemma 6, part 1.** The space `D` is compact, metrizable and zero-dimensional, `T` is a homeomorphism, the sets `A₀`, `A₁`, `A₂` are clopen, and `T` takes `A₀` and `A₁` into `A₂`. -/
theorem lemma6_one : CompactSpace D ∧ TopologicalSpace.MetrizableSpace D ∧ TopologicalSpace.IsTopologicalBasis {U : Set D | IsClopen U} ∧
    ((∀ n j, D.shift 1 (D.cyc n j) = D.cyc n (j + 1)) ∧ (∀ e k, D.shift 1 (D.line e k) = D.line e (k + 1)) ∧ D.shift 1 D.inf = D.inf) ∧
      (∀ e, IsClopen (D.A e)) ∧ MapsTo (D.shift 1) (D.A 0) (D.A 2) ∧ MapsTo (D.shift 1) (D.A 1) (D.A 2) :=
  ⟨inferInstance, inferInstance, isTopologicalBasis_isClopen, ⟨fun n j => congrArg (D.cyc n) (by push_cast; rfl), fun _ _ => rfl, rfl⟩, D.isClopen_A, D.shift_A_zero, D.shift_A_one⟩

/-- **The topology of `D`** (Section 5): the points of the cycles are isolated, and the sets of the text are neighborhood bases at the points of the two lines and at `∞`. -/
theorem topology_D : (∀ n j, IsOpen ({D.cyc n j} : Set D)) ∧ (∀ e k, (𝓝 (D.line e k)).HasBasis (fun N : ℕ => 2 * |k| + 2 < N) (D.tail e k)) ∧
    (𝓝 D.inf).HasBasis (fun m : ℕ => 2 ≤ m) D.far := ⟨D.isOpen_cyc, D.hasBasis_line, D.hasBasis_inf⟩

/-- **Lemma 6, part 2.** Let `m_n` be positive rational numbers such that `∑ m_n` and `∑ n m_n` are rational. The function that gives each point of the cycle `n` the mass `m_n`, and the other
points mass zero, is rational on clopen sets, invariant under `T` and positive on nonempty clopen sets. Its values on `A₀` and `A₁` are `∑ m_n`, and on `A₂` it is `∑ (2 n - 2) m_n`. The index
`n` counts from zero, so `n` stands for `n + 2` in the text. -/
theorem lemma6_two (w : Weights) : (∀ U, IsClopen U → HasSum (fun n => (w.m n : ℝ) * {j : ZMod (2 * (n + 2)) | D.cyc n j ∈ U}.ncard) (w.ν U)) ∧
    (∀ U, IsClopen U → w.ν (D.shift 1 ⁻¹' U) = w.ν U) ∧ (∀ U, IsClopen U → U.Nonempty → 0 < w.ν U) ∧ HasSum (fun n => (w.m n : ℝ)) (w.ν (D.A 0)) ∧ w.ν (D.A 1) = w.ν (D.A 0) ∧
      HasSum (fun n : ℕ => (2 * ((n : ℝ) + 2) - 2) * w.m n) (w.ν (D.A 2)) :=
  ⟨fun _ hU => w.hasSum_ν hU, fun _ hU => w.ν_shift 1 hU, fun U hU hne => w.posOn_ν U (subset_univ _) hU hne, by rw [w.ν_A_zero]; exact w.hasSum_zero, by rw [w.ν_A_one, w.ν_A_zero],
    w.hasSum_A_two⟩

/-- **Lemma 6, part 3.** Let `Q` have a rational positive mass `ν_Q` and a charge `λ_Q`. On `S = D × Q × P` let `T₂ = T × id × Λ`, let `ν_S` be the product mass, and let `μ_S` be the sum of
the product term and `μ_as`. The sum that defines `μ_as` is finite. Both `ν_S` and `μ_S` are invariant under `T₂`, which has no periodic point. The values of `μ_S` on the parts over `A₀`, `A₁`,
`A₂` are `λ_Q(Q)`, `0` and `-λ_Q(Q)`. The pair is filling on every clopen set. -/
theorem lemma6_three {𝓕 : Type} (B : Base 𝓕) (w : Weights) {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] (νQ : Charge Q ℚ) (hQ : PosOn νQ univ) (lam : Charge Q (𝓕 → ℚ)) (p₀ : B.P) :
    (∀ U, IsClopen U → (support fun k : ℤ => lam {y | ((D.line false k, y), (B.Λ ^ k) p₀) ∈ U} - lam {y | ((D.inf, y), (B.Λ ^ k) p₀) ∈ U}).Finite) ∧
    (∀ U, SSpace.charge w νQ lam p₀ U =
      ∑ᶠ k : ℤ, (lam {y | ((D.line false k, y), (B.Λ ^ k) p₀) ∈ U} - lam {y | ((D.inf, y), (B.Λ ^ k) p₀) ∈ U}) + SSpace.product B w νQ U) ∧
    (∀ (W : Set D) (V : Set Q) (Y : Set B.P), IsClopen W → IsClopen V → SSpace.mass B w νQ ((W ×ˢ V) ×ˢ Y) = algebraMap ℚ B.K (w.ν W * νQ V) * B.ν Y ∧
      SSpace.product B w νQ ((W ×ˢ V) ×ˢ Y) = (w.ν W * νQ V) • B.μ 0 Y) ∧
    (∀ U, IsClopen U → SSpace.mass B w νQ (SSpace.step B Q ⁻¹' U) = SSpace.mass B w νQ U ∧ SSpace.charge w νQ lam p₀ (SSpace.step B Q ⁻¹' U) = SSpace.charge w νQ lam p₀ U) ∧
    (∀ x : SSpace B Q, ∀ n : ℕ, 0 < n → (SSpace.step B Q)^[n] x ≠ x) ∧
    (SSpace.charge w νQ lam p₀ (SSpace.over B Q 0) = lam univ ∧ SSpace.charge w νQ lam p₀ (SSpace.over B Q 1) = 0 ∧ SSpace.charge w νQ lam p₀ (SSpace.over B Q 2) = -lam univ) ∧
    ∀ A : Set (SSpace B Q), FillsOn ((SSpace.mass B w νQ).pair (SSpace.charge w νQ lam p₀)) A := by
  refine ⟨fun U hU => SSpace.finite_term lam p₀ hU, fun U => rfl, fun W V Y hW hV => ⟨?_, ?_⟩, fun U hU => ⟨SSpace.mass_step w νQ hU, SSpace.charge_step w νQ lam p₀ hU⟩,
    fun x n hn => SSpace.no_periodic x hn, ⟨?_, ?_, ?_⟩, fun A => (SSpace.fillsOn w νQ lam p₀ hQ).mono (subset_univ _)⟩
  · rw [SSpace.mass, massProd_rect _ _ (hW.prod hV), SSpace.base, mulCharge_rect _ _ hW]
  · rw [SSpace.product, chargeProd_rect _ _ (hW.prod hV), SSpace.base, mulCharge_rect _ _ hW]
  · exact (SSpace.charge_part w νQ lam p₀ 0 isClopen_univ).trans (ite_eq_left rfl)
  · exact (SSpace.charge_part w νQ lam p₀ 1 isClopen_univ).trans ((ite_eq_right (by decide)).trans (ite_eq_left rfl))
  · exact (SSpace.charge_part w νQ lam p₀ 2 isClopen_univ).trans ((ite_eq_right (by decide)).trans (ite_eq_right (by decide)))

/-! ### Lemma 10 and Proposition 7 -/

/-- **Lemma 10.** Let `h = d - 1`. The weights `β_k = 3 ^ (-|2 k + h|) / S_d` have the sum `1` and satisfy `β_k = β_{-k-h}`. Hence `χ(-r) = χ(r)` and `∑ χ(r) = d`. For `r ≥ h` we have
`χ(r + 1) = χ(r) / 9`. All these numbers are rational by definition. -/
theorem lemma10 (d : ℕ) : (∀ k : ℤ, β d k = (1 / 3) ^ (2 * k + (d - 1 : ℤ)).natAbs / if d % 2 = 1 then 5 / 4 else 3 / 4) ∧ HasSum (fun k => (β d k : ℝ)) 1 ∧
    (∀ k : ℤ, β d k = β d (-k - (d - 1))) ∧ (∀ r : ℤ, χ d (-r) = χ d r) ∧ HasSum (fun r => (χ d r : ℝ)) d ∧ ∀ r : ℤ, (d : ℤ) - 1 ≤ r → χ d (r + 1) = χ d r / 9 :=
  ⟨fun _ => rfl, hasSum_β d, fun k => (β_symm d k).symm, χ_symm d, hasSum_χ d, fun _ hr => χ_succ hr⟩

/-- **The total mass in Proposition 7** is `N`, the sum of the masses of the levels, where `N₀ = h ^ (2 m)` and `N_j = d h ^ (2 m - j)`. -/
theorem total_mass (p : Par) (i : Bool) : p.nu i univ = ENNReal.ofReal (∑ j, p.mass j : ℚ) ∧
    ∀ j : Fin (2 * p.m + 1), p.mass j = if j.1 = 0 then (p.h : ℚ) ^ (2 * p.m) else p.d * (p.h : ℚ) ^ (2 * p.m - j.1) := ⟨Par.nu_univ, fun _ => rfl⟩

/-! ### Lemma 15 -/

/-- **Lemma 15.** The triples in (8) are filling on every clopen part of the new vertex space. On the centers of side `0` this remains true after `Θ` is replaced by `Θ + r Δ`, for every `r`
in the field. -/
theorem lemma15 {p : Par} {n q : ℕ} (X : Star p n q) : (∀ A : Set X.V, FillsOn (X.val 0) A) ∧ ∀ (r : X.K) (A : Set X.V), A ⊆ range (X.ce false) → FillsOn (X.val r) A :=
  ⟨fun _ => (X.fillsOn_val 0).mono (subset_univ _), fun r _ _ => (X.fillsOn_val r).mono (subset_univ _)⟩

/-- A clopen set of mass zero in a filling pair has charge zero (remark after Lemma 18). -/
theorem charge_of_mass_zero {X F Γ : Type*} [TopologicalSpace X] [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ : Charge X (F × Γ)} {A U : Set X}
    (h : FillsOn κ A) (hU : U ⊆ A) (hUc : IsClopen U) (h0 : (κ U).1 = 0) : (κ U).2 = 0 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [κ.empty]; rfl
  · exact absurd h0 (h.pos U hU hUc hne).ne'

/-! ### Values in the text -/

/-- **The case `q = d`** (Section 9.1): there is one group, and it contains every arm. -/
theorem one_group {d : ℕ} (j : Fin d) : grp 1 j = 0 := Nat.mod_one _

/-- **Figure 1.** For degree three at depth two, a surplus of at least two at the first interface forces the endpoint lower bound. -/
theorem figure1 {k Y₀ b₁ : ℕ} (hs : k + 2 ≤ Y₀) (h₁ : 2 * (Y₀ - k) ≤ b₁) (h₂ : 2 ^ 2 * b₁ ≤ k) : 4 ≤ b₁ ∧ 16 ≤ k := by
  omega

/-- **Figure 3.** For `d = 4` and `q = 2` the coefficients are `2, 2, -2, -2`, and the selected indices are the first and the third. -/
theorem figure3 : (fun j : Fin 4 => coef 2 j) = ![2, 2, -2, -2] ∧ (Finset.univ.filter fun j : Fin 4 => grp 2 j = 0) = {0, 2} := by
  constructor
  · funext j; fin_cases j <;> rfl
  · decide

/-- **Figure 2.** The slice `n = 4` of the text has the number `r(4) = -1`. With the residue `-1` in the tests its demand is `k`, and with the residue `0` it is zero. -/
theorem figure2 {d : ℕ} (hd : 3 ≤ d) (k : ℕ) : markNo 2 = -1 ∧ resid d (-1) k (markNo 2) = k ∧ resid d 0 k (markNo 2) = 0 := by
  classical
  have h1 : markNo 2 = -1 := markNo_even 1
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, resid_coe]; exact ite_eq_left (by push_cast; rfl)
  · rw [h1, resid_coe]
    refine ite_eq_right fun h => ?_
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h2 := Int.le_of_dvd (by norm_num) ((dvd_neg (a := (d : ℤ)) (b := 1)).1 h)
    omega

end Paper11
