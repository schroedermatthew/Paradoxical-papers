import Paper3.Basic
import Paper3.Necessity
import Paper3.Theorem1
import Paper3.Words

/-!
# Paper 3, §§1.2, 2.4, and 10.1: Helper submonoids, Figure 1, Corollary 3, and Rev34 special cases

Formalizes:
- Helper additive submonoids (`mulMonoid`, `threshMonoid`, `rev34_13_11_monoid`, `conductorMonoid`).
- **§1.3**: the two specializations of Theorem 1 (`admissibleFive_same_S`,
  `admissibleFive_same_sides`).
- **§1.2 (Figure 1)**: `example_fig1`.
- **§2.4 (Corollary 3)**: `corollary3_sufficient` and full-generality `corollary3`.
- **§10.1 (Rev34 §§13.7–13.13)**: `rev34_divisibility`, `rev34_cubic_M`, `rev34_13_11_realized`,
  `rev34_threshold_realized`, and `rev34_arbitrary_conductor`, exposing all six spectra (and the
  word spectrum `W = dℕ₀` where claimed).
-/

noncomputable section
open Classical

namespace Paper3
namespace Examples

open Theorem1 Words PartialForests Assembly

/-! ### Helper additive submonoids of `ℕ` -/

/-- The submonoid `dℕ₀ = {n : ℕ | d ∣ n}`. -/
def mulMonoid (d : ℕ) : AddSubmonoid ℕ where
  carrier := {n | d ∣ n}
  zero_mem' := dvd_zero d
  add_mem' := fun ha hb => dvd_add ha hb

@[simp] theorem mem_mulMonoid {d n : ℕ} : n ∈ mulMonoid d ↔ d ∣ n := Iff.rfl

theorem d_mem_mulMonoid (d : ℕ) : d ∈ mulMonoid d := dvd_refl d

/-- Threshold numerical semigroup `{0} ∪ {n : ℕ | t ≤ n}` (for any `t : ℕ`). -/
def threshMonoid (t : ℕ) : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ t ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

@[simp] theorem mem_threshMonoid {t n : ℕ} : n ∈ threshMonoid t ↔ n = 0 ∨ t ≤ n := Iff.rfl

theorem isNumericalSemigroup_threshMonoid (t : ℕ) : IsNumericalSemigroup (threshMonoid t) := by
  refine (Finset.finite_toSet (Finset.range t)).subset fun n hn => ?_
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_threshMonoid, not_or, not_le] at hn
  simp [hn.2]

/-- Uniform helper: when all four one-sided spectra equal a numerical semigroup `S` containing `d`
and `d ∈ M ≤ S`, `(M, S, S, S, S)` is admissible (`AdmissibleFive`)! -/
theorem admissibleFive_same_S {d : ℕ} {M S : AddSubmonoid ℕ}
    (hScof : IsNumericalSemigroup S) (hdM : d ∈ M) (hMS : M ≤ S) :
    AdmissibleFive d M S S S S where
  u0_cofin := hScof
  u1_cofin := hScof
  t0_cofin := hScof
  t1_cofin := hScof
  d_mem := hdM
  m_le_u0 := hMS
  m_le_u1 := hMS
  u0_le_t0 := le_rfl
  u1_le_t1 := le_rfl
  comp_u0 := fun k hk => by simpa [smul_eq_mul] using S.nsmul_mem hk (d - 1)
  comp_u1 := fun k hk => by simpa [smul_eq_mul] using S.nsmul_mem hk (d - 1)
  comp_t0 := fun k hk => by simpa [smul_eq_mul] using S.nsmul_mem hk (d - 1)
  comp_t1 := fun k hk => by simpa [smul_eq_mul] using S.nsmul_mem hk (d - 1)

/-- **§1.3**: The lists of [OS26, Theorem 2]. On each side the clopen and the Borel list are equal,
and the perfect list is the intersection of the two sides. -/
theorem admissibleFive_same_sides {d : ℕ} {T0 T1 : AddSubmonoid ℕ}
    (h0 : IsNumericalSemigroup T0) (h1 : IsNumericalSemigroup T1) (hd0 : d ∈ T0) (hd1 : d ∈ T1)
    (hc0 : ∀ k ∈ T0, (d - 1) * k ∈ T1) (hc1 : ∀ k ∈ T1, (d - 1) * k ∈ T0) :
    AdmissibleFive d (T0 ⊓ T1) T0 T1 T0 T1 where
  u0_cofin := h0
  u1_cofin := h1
  t0_cofin := h0
  t1_cofin := h1
  d_mem := ⟨hd0, hd1⟩
  m_le_u0 := inf_le_left
  m_le_u1 := inf_le_right
  u0_le_t0 := le_rfl
  u1_le_t1 := le_rfl
  comp_u0 := hc0
  comp_u1 := hc1
  comp_t0 := hc0
  comp_t1 := hc1

/-! ### 1. §1.2 Figure 1 example (`d = 3`, `1 ∈ B`, `1 ∉ C₀ ∪ C₁`, `2 ∈ C₁ \ C₀`, `C = 3ℕ₀`) -/

theorem fig1_admissible :
    AdmissibleFive 3 (mulMonoid 3) (threshMonoid 3) (threshMonoid 2) ⊤ ⊤ where
  u0_cofin := isNumericalSemigroup_threshMonoid 3
  u1_cofin := isNumericalSemigroup_threshMonoid 2
  t0_cofin := by simp [IsNumericalSemigroup]
  t1_cofin := by simp [IsNumericalSemigroup]
  d_mem := dvd_refl 3
  m_le_u0 := fun n hn => by
    rcases hn with ⟨q, rfl⟩
    cases q with
    | zero => exact Or.inl rfl
    | succ q => exact Or.inr (by omega)
  m_le_u1 := fun n hn => by
    rcases hn with ⟨q, rfl⟩
    cases q with
    | zero => exact Or.inl rfl
    | succ q => exact Or.inr (by omega)
  u0_le_t0 := le_top
  u1_le_t1 := le_top
  comp_u0 := fun k hk => by rcases hk with rfl | h; exact Or.inl rfl; exact Or.inr (by omega)
  comp_u1 := fun k hk => by rcases hk with rfl | h; exact Or.inl rfl; exact Or.inr (by omega)
  comp_t0 := fun _ _ => trivial
  comp_t1 := fun _ _ => trivial

/-- **§1.2 (Figure 1)**: Minimal cubic 4-colored Cantor forest with no invariant probability
having a 1-copy Baire-1 (hence Borel) perfect matching (`1 ∈ B`), NO clopen coverage of either
side on 1 copy (`1 ∉ C₀`, `1 ∉ C₁`), clopen coverage of side 1 only on 2 copies (`2 ∈ C₁ \ C₀`),
and `C = 3ℕ₀`! -/
theorem example_fig1 :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      1 ∈ G.bairePerfect ∧ 1 ∈ G.borelPerfect ∧
      1 ∉ G.clopenSide false ∧ 1 ∉ G.clopenSide true ∧
      2 ∈ G.clopenSide true ∧ 2 ∉ G.clopenSide false ∧
      G.clopenPerfect = {n | 3 ∣ n} := by
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, _, _, hBP, _, _, hBaP⟩ :=
    theorem1_sufficient (d := 3) (by omega) fig1_admissible
  refine ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    ?_, ?_, ?_, ?_, ?_, ?_, hCP⟩
  · rw [hBaP]; exact ⟨trivial, trivial⟩
  · rw [hBP]; exact ⟨trivial, trivial⟩
  · rw [hCS0]; simp [threshMonoid]
  · rw [hCS1]; simp [threshMonoid]
  · rw [hCS1]; exact Or.inr le_rfl
  · rw [hCS0]; simp [threshMonoid]

/-! ### 2. §2.4 Corollary 3 (prescribing `(C, C₀, B) = (M, U, S)`) -/

/-- **Corollary 3 (sufficiency, §2.4)**: Every admissible triple `(M, U, S)` is realized as
`(C, C₀, B)` on a minimal `d`-regular `(d + 1)`-colored Cantor forest with no invariant
probability and Baire class 1 attainment of `B`. -/
theorem corollary3_sufficient {d : ℕ} (hd : 3 ≤ d)
    {M U S : AddSubmonoid ℕ} (h3 : AdmissibleThree d M U S) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = (U : Set ℕ) ∧
      G.borelPerfect = (S : Set ℕ) ∧
      G.bairePerfect = (S : Set ℕ) := by
  obtain ⟨h5, hInter⟩ := corollary3_lift h3
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, _, _, _, hBP, _, _, hBaP⟩ :=
    theorem1_sufficient hd h5
  have hInterSet : ((U ⊔ S : AddSubmonoid ℕ) : Set ℕ) ∩ (S : Set ℕ) = (S : Set ℕ) := by
    change (((U ⊔ S) ⊓ S : AddSubmonoid ℕ) : Set ℕ) = (S : Set ℕ)
    rw [hInter]
  rw [hInterSet] at hBP hBaP
  exact ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hBP, hBaP⟩

/-- **Corollary 3 (Paper 3, §2.4)**: Complete iff characterization of triples `(C, C₀, B) = (M, U, S)`
on `d`-regular bipartite Cantor graphs (`d ≥ 3`) with no invariant probability on clopens.
Necessity holds for every finite-color `d`-regular Cantor graph; sufficiency
(`corollary3_sufficient`) gives a minimal `(d + 1)`-colored Cantor forest with Baire class 1
attainment of `B`. -/
theorem corollary3 {d : ℕ} (hd : 3 ≤ d)
    (M U S : AddSubmonoid ℕ) :
    (∃ (V I : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
       (_ : Fintype I) (G : ColorGraph V I),
       IsCantor V ∧ G.Regular d ∧ ¬ G.HasInvariantProb ∧
       G.clopenPerfect = (M : Set ℕ) ∧
       G.clopenSide false = (U : Set ℕ) ∧
       G.borelPerfect = (S : Set ℕ)) ↔
    AdmissibleThree d M U S := by
  constructor
  · rintro ⟨V, I, _, _, _, _, G, _, hreg, hno, hC, hU0, hB⟩
    obtain ⟨hadm, hBeq⟩ := G.theorem1_necessary hreg (by omega) hno
    have h3 := corollary3_necessary hadm
    have hMeq : G.clopenPerfectMonoid = M := SetLike.ext' hC
    have hUeq : G.clopenSideMonoid false = U := SetLike.ext' hU0
    have hSeq : G.borelSideMonoid false ⊓ G.borelSideMonoid true = S := by
      apply SetLike.ext'
      change (G.borelSide false ∩ G.borelSide true) = (S : Set ℕ)
      rw [← hBeq, hB]
    rwa [hMeq, hUeq, hSeq] at h3
  · intro h3
    obtain ⟨V, _, _, _, G, hC, _, hR, _, hNo, hCP, hCS0, hBP, _⟩ := corollary3_sufficient hd h3
    exact ⟨V, Fin (d + 1), inferInstance, inferInstance, inferInstance, inferInstance, G,
      hC, hR, hNo, hCP, hCS0, hBP⟩

/-! ### 3. §10.1 Rev34 special cases (§§13.7–13.13) -/

/-- **§10.1 / [Rev34, §13.8]**: For every `d ≥ 3`, there is a minimal `d`-regular `(d + 1)`-colored
Cantor forest with no invariant probability having `C₀ = C₁ = B₀ = B₁ = B = ℕ₀` and `C = W = dℕ₀`! -/
theorem rev34_divisibility {d : ℕ} (hd : 3 ≤ d) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = {n | d ∣ n} ∧
      G.clopenSide false = Set.univ ∧ G.clopenSide true = Set.univ ∧
      G.borelSide false = Set.univ ∧ G.borelSide true = Set.univ ∧
      G.borelPerfect = Set.univ ∧
      wordSpectrum G = {n | d ∣ n} := by
  have : NeZero d := ⟨by omega⟩
  have hadm : AdmissibleFive d (mulMonoid d) ⊤ ⊤ ⊤ ⊤ :=
    admissibleFive_same_S (by simp [IsNumericalSemigroup]) (d_mem_mulMonoid d) le_top
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _, hW⟩ :=
    Theorem1.realize_with hd hadm
      (fun G => wordSpectrum G = {k | setGcd ((mulMonoid d : AddSubmonoid ℕ) : Set ℕ) ∣ k})
      (fun hm AF => proposition7 hd hm (d_mem_mulMonoid d) AF)
  have hgcd : setGcd ((mulMonoid d : AddSubmonoid ℕ) : Set ℕ) = d :=
    Nat.dvd_antisymm (setGcd_dvd (d_mem_mulMonoid d)) (dvd_setGcd fun n hn => hn)
  rw [hgcd] at hW
  exact ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    hCP, by simpa using hCS0, by simpa using hCS1, by simpa using hBS0, by simpa using hBS1,
    by simpa using hBP, hW⟩

/-- **§10.1 / [Rev34, §13.10]**: For `d = 3` and any additive submonoid `M` containing `3`,
there is a minimal cubic 4-colored Cantor forest with `C₀ = C₁ = B₀ = B₁ = B = ℕ₀`, `C = M`,
and `1 ∈ wordSpectrum G` whenever `M ≠ 3ℕ₀`! -/
theorem rev34_cubic_M
    (M : AddSubmonoid ℕ) (h3 : 3 ∈ M) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = Set.univ ∧ G.clopenSide true = Set.univ ∧
      G.borelSide false = Set.univ ∧ G.borelSide true = Set.univ ∧
      G.borelPerfect = Set.univ ∧
      (M ≠ mulMonoid 3 → 1 ∈ wordSpectrum G) := by
  have hadm : AdmissibleFive 3 M ⊤ ⊤ ⊤ ⊤ :=
    admissibleFive_same_S (by simp [IsNumericalSemigroup]) h3 le_top
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _, hW⟩ :=
    Theorem1.realize_with (d := 3) le_rfl hadm
      (fun G => wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k})
      (fun hm AF => proposition7 (d := 3) le_rfl hm h3 AF)
  refine ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    hCP, by simpa using hCS0, by simpa using hCS1, by simpa using hBS0, by simpa using hBS1,
    by simpa using hBP, fun hne => ?_⟩
  have hex : ∃ n ∈ M, ¬ (3 ∣ n) := by
    by_contra hall; push Not at hall
    apply hne; apply le_antisymm
    · exact hall
    · rintro n ⟨q, rfl⟩; simpa [smul_eq_mul, mul_comm] using M.nsmul_mem h3 q
  obtain ⟨n, hnM, hndvd⟩ := hex
  have hd3 : setGcd (M : Set ℕ) ∣ 3 := setGcd_dvd h3
  have hdn : setGcd (M : Set ℕ) ∣ n := setGcd_dvd hnM
  have hpos : 0 < setGcd (M : Set ℕ) := setGcd_pos ⟨3, h3, by omega⟩
  have hle3 : setGcd (M : Set ℕ) ≤ 3 := Nat.le_of_dvd (by omega) hd3
  have h1 : setGcd (M : Set ℕ) = 1 := by
    have hcases : setGcd (M : Set ℕ) = 1 ∨ setGcd (M : Set ℕ) = 2 ∨ setGcd (M : Set ℕ) = 3 := by omega
    rcases hcases with h | h | h
    · exact h
    · rw [h] at hd3; omega
    · rw [h] at hdn; exact (hndvd hdn).elim
  rw [hW, h1]; exact one_dvd 1

/-- **[Rev34, §13.11]** list `S = {0, d - 1, d} ∪ [2(d - 1), ∞)` as an `AddSubmonoid ℕ`. -/
def rev34_13_11_monoid (d : ℕ) : AddSubmonoid ℕ where
  carrier := {k | k = 0 ∨ k = d - 1 ∨ k = d ∨ 2 * (d - 1) ≤ k}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha | ha | ha) (rfl | hb | hb | hb) <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl (by omega)) |
            exact Or.inr (Or.inr (Or.inl (by omega))) | exact Or.inr (Or.inr (Or.inr (by omega)))

/-- **§10.1 / [Rev34, §13.11]**: Realizes `C = W = dℕ₀` and `C₀ = C₁ = B₀ = B₁ = B = {0, d-1, d} ∪ [2(d-1), ∞)`
on a minimal `d`-regular `(d + 1)`-colored Cantor forest with no invariant probability. -/
theorem rev34_13_11_realized {d : ℕ} (hd : 3 ≤ d) :
    let S : Set ℕ := {k | k = 0 ∨ k = d - 1 ∨ k = d ∨ 2 * (d - 1) ≤ k}
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = {n | d ∣ n} ∧
      wordSpectrum G = {n | d ∣ n} ∧
      G.clopenSide false = S ∧ G.clopenSide true = S ∧
      G.borelSide false = S ∧ G.borelSide true = S ∧
      G.borelPerfect = S := by
  intro S
  have hScof : IsNumericalSemigroup (rev34_13_11_monoid d) := by
    refine (Finset.finite_toSet (Finset.range (2 * (d - 1)))).subset fun k hk => ?_
    simp only [Set.mem_compl_iff, SetLike.mem_coe, rev34_13_11_monoid, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_or, not_le] at hk
    simp [hk.2.2.2]
  have hMS : mulMonoid d ≤ rev34_13_11_monoid d := by
    rintro n ⟨q, rfl⟩
    cases q with
    | zero => exact Or.inl rfl
    | succ q =>
      cases q with
      | zero => exact Or.inr (Or.inr (Or.inl (by omega)))
      | succ q => exact Or.inr (Or.inr (Or.inr (calc 2 * (d - 1) ≤ d * 2 := by omega
          _ ≤ d * (q + 1 + 1) := Nat.mul_le_mul_left d (by omega))))
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _, hW⟩ :=
    Theorem1.realize_with hd (admissibleFive_same_S hScof (d_mem_mulMonoid d) hMS)
      (fun G => wordSpectrum G = {k | setGcd ((mulMonoid d : AddSubmonoid ℕ) : Set ℕ) ∣ k})
      (fun hm AF => proposition7 hd hm (d_mem_mulMonoid d) AF)
  have hgcd : setGcd ((mulMonoid d : AddSubmonoid ℕ) : Set ℕ) = d :=
    Nat.dvd_antisymm (setGcd_dvd (d_mem_mulMonoid d)) (dvd_setGcd fun n hn => hn)
  rw [hgcd] at hW
  exact ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    hCP, hW, hCS0, hCS1, hBS0, hBS1, by rw [hBP, Set.inter_self]; rfl⟩

/-- **[Rev34, §§13.7, 13.12–13.13]**: Threshold `S = {0} ∪ [d - 1, ∞)` realized as
`C₀ = C₁ = B₀ = B₁ = B = S` with `M = dℕ₀` (giving `W = dℕ₀`) or `M = S` (giving `W = ℕ₀`);
in particular 1-copy Borel coverage fails (`1 ∉ B₀ ∧ 1 ∉ B₁`)! -/
theorem rev34_threshold_realized {d : ℕ} (hd : 3 ≤ d)
    (sameClopen : Bool) :
    let M := if sameClopen then threshMonoid (d - 1) else mulMonoid d
    let S : Set ℕ := {k | k = 0 ∨ d - 1 ≤ k}
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k} ∧
      G.clopenSide false = S ∧ G.clopenSide true = S ∧
      G.borelSide false = S ∧ G.borelSide true = S ∧
      G.borelPerfect = S ∧
      1 ∉ G.borelSide false ∧ 1 ∉ G.borelSide true := by
  intro M S
  have hdT : d ∈ threshMonoid (d - 1) := Or.inr (by omega)
  have hMS : M ≤ threshMonoid (d - 1) := by
    cases sameClopen
    · rintro n ⟨q, rfl⟩
      cases q with
      | zero => exact Or.inl rfl
      | succ q => exact Or.inr (calc d - 1 ≤ d * 1 := by omega
          _ ≤ d * (q + 1) := Nat.mul_le_mul_left d (by omega))
    · exact le_rfl
  have hdM : d ∈ M := by cases sameClopen; exact d_mem_mulMonoid d; exact hdT
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _, hW⟩ :=
    Theorem1.realize_with hd (admissibleFive_same_S (isNumericalSemigroup_threshMonoid (d - 1)) hdM hMS)
      (fun G => wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k})
      (fun hm AF => proposition7 hd hm hdM AF)
  refine ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo, hCP, hW,
    hCS0, hCS1, hBS0, hBS1, by rw [hBP, Set.inter_self]; rfl, ?_, ?_⟩
  · rw [hBS0]; simp [threshMonoid]; omega
  · rw [hBS1]; simp [threshMonoid]; omega

/-- **§10.1**: On any `d`-regular graph of §1.1, every multiple of `d` works, so the least
positive count in every spectrum is at most `d`. -/
theorem first_positive_le_d {V I : Type} [TopologicalSpace V] [Fintype I]
    {G : ColorGraph V I} {d : ℕ} (hd : 1 ≤ d) (hreg : G.Regular d) :
    ∃ k, 0 < k ∧ k ≤ d ∧ k ∈ G.clopenPerfect :=
  ⟨d, by omega, le_rfl, G.degree_mem_clopenPerfect hreg⟩

/-- **§10.1 (arbitrary conductor)**: `S = dℕ₀ ∪ [N, ∞)` for any `N > d`. -/
def conductorMonoid (d N : ℕ) : AddSubmonoid ℕ where
  carrier := {k | d ∣ k ∨ N ≤ k}
  zero_mem' := Or.inl (dvd_zero d)
  add_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (dvd_add ha hb)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- **§10.1 (arbitrary conductor)**: For any `N > d ≥ 3`, realizes `C₀ = C₁ = B₀ = B₁ = B = dℕ₀ ∪ [N, ∞)`
with `M = dℕ₀` or `M = S` (and matching word spectrum `W = gcd(M)ℕ₀`), least positive count `d`,
and exact conductor `N` whenever `d ∣ N`. -/
theorem rev34_arbitrary_conductor {d N : ℕ} (hd : 3 ≤ d) (hNd : d < N)
    (sameClopen : Bool := false) :
    let S : Set ℕ := {k | d ∣ k ∨ N ≤ k}
    let M := if sameClopen then conductorMonoid d N else mulMonoid d
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k} ∧
      G.clopenSide false = S ∧ G.clopenSide true = S ∧
      G.borelSide false = S ∧ G.borelSide true = S ∧
      G.borelPerfect = S ∧
      (∀ k, 0 < k → k ∈ G.borelPerfect → d ≤ k) ∧
      (d ∣ N → N - 1 ∉ G.borelPerfect ∧ ∀ k ≥ N, k ∈ G.borelPerfect) := by
  intro S M
  have hScof : IsNumericalSemigroup (conductorMonoid d N) := by
    refine (Finset.finite_toSet (Finset.range N)).subset fun k hk => ?_
    simp only [Set.mem_compl_iff, SetLike.mem_coe, conductorMonoid, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_or, not_le] at hk
    simp [hk.2]
  have hdC : d ∈ conductorMonoid d N := Or.inl (dvd_refl d)
  have hMS : M ≤ conductorMonoid d N := by
    cases sameClopen
    · exact fun _ h => Or.inl h
    · exact le_rfl
  have hdM : d ∈ M := by cases sameClopen; exact d_mem_mulMonoid d; exact hdC
  obtain ⟨V, _, _, _, G, hC, hF, hR, hMin, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _, hW⟩ :=
    Theorem1.realize_with hd (admissibleFive_same_S hScof hdM hMS)
      (fun G => wordSpectrum G = {k | setGcd (M : Set ℕ) ∣ k})
      (fun hm AF => proposition7 hd hm hdM AF)
  have hBP' : G.borelPerfect = S := by simpa [conductorMonoid, S] using hBP
  refine ⟨V, inferInstance, inferInstance, inferInstance, G, hC, hF, hR, hMin, hNo,
    hCP, hW, hCS0, hCS1, hBS0, hBS1, hBP', ?_, ?_⟩
  · intro k hkpos hkB
    rw [hBP'] at hkB
    rcases hkB with hdvd | hge
    · exact Nat.le_of_dvd hkpos hdvd
    · omega
  · intro hdN
    rw [hBP']
    refine ⟨?_, fun k hk => Or.inr hk⟩
    rintro (hdvd | hge)
    · have h1 : d ∣ 1 := by
        have hsub : N - (N - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hdN hdvd
      have := Nat.le_of_dvd (by omega) h1; omega
    · omega

end Examples
end Paper3
