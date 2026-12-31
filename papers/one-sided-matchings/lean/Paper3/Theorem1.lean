import Paper3.Thm1BairePerf

/-!
# Paper 3, §1.2 & §§8.1–8.3: Main Theorem 1 (`realize_with`, `theorem1_sufficient`, `theorem1`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Theorem1

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly TableAlgebra

/-! ### 6. Main Theorem 1 (`theorem1_sufficient` and `theorem1`) -/

/-- Helper: given cofinite submonoids `U0, U1` and `d ≥ 3`, find `m ≥ 1` such that every missing
element of `U0` or `U1` is `< (d - 1) ^ (2 * m - 1)`. -/
theorem exists_depth_bound {d : ℕ} (hd : 3 ≤ d) {U0 U1 : AddSubmonoid ℕ}
    (h0 : IsNumericalSemigroup U0) (h1 : IsNumericalSemigroup U1) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ n, n ∉ U0 → n < (d - 1) ^ (2 * m - 1)) ∧
      (∀ n, n ∉ U1 → n < (d - 1) ^ (2 * m - 1)) := by
  have hfin : ((U0 : Set ℕ)ᶜ ∪ (U1 : Set ℕ)ᶜ).Finite := h0.union h1
  let B : ℕ := hfin.toFinset.sup id + 1
  have hgrow : ∀ m : ℕ, m ≤ (d - 1) ^ m := fun m => by
    have h2 : 2 ≤ d - 1 := by omega
    exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h2 m)).le
  let m : ℕ := max 1 B
  refine ⟨m, le_max_left 1 B, ?_, ?_⟩
  · intro n hn
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Or.inl hn)
    have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    have h1' : B ≤ 2 * m - 1 := by simp only [m]; omega
    have h2' := hgrow (2 * m - 1)
    omega
  · intro n hn
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Or.inr hn)
    have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    have h1' : B ≤ 2 * m - 1 := by simp only [m]; omega
    have h2' := hgrow (2 * m - 1)
    omega

/-- Retain any property of the assembled forest along with its six spectra.
Section 8.4 uses this to obtain the word spectrum on this very forest. -/
theorem realize_with {d : ℕ} (hd : 3 ≤ d)
    {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1)
    (P : ∀ {V : Type} [TopologicalSpace V], ColorGraph V (Fin (d + 1)) → Prop)
    (hp : ∀ [NeZero d] {m : ℕ} (hm : 1 ≤ m)
      (AF : AssembledForest hd hm (genVec d T0) (genVec d T1)
        (genVec d U0) (genVec d U1) (genVec d M)), P AF.G) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = (U0 : Set ℕ) ∧
      G.clopenSide true = (U1 : Set ℕ) ∧
      G.borelSide false = (T0 : Set ℕ) ∧
      G.borelSide true = (T1 : Set ℕ) ∧
      G.borelPerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) ∧
      G.baireSide false = (T0 : Set ℕ) ∧
      G.baireSide true = (T1 : Set ℕ) ∧
      G.bairePerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) ∧ P G := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨m, hm, hdU0, hdU1⟩ := exists_depth_bound hd hadm.u0_cofin hadm.u1_cofin
  obtain ⟨AF⟩ := exists_assembledForest hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M)
  let V := AssembledV hd hm (genVec d T0) (genVec d T1) (genVec d U0) (genVec d U1) (genVec d M) AF.P
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have hdT0 : ∀ n, n ∉ T0 → n < (d - 1) ^ (2 * m - 1) := fun n hn => hdU0 n (fun hu => hn (hadm.u0_le_t0 hu))
  have hdT1 : ∀ n, n ∉ T1 → n < (d - 1) ^ (2 * m - 1) := fun n hn => hdU1 n (fun hu => hn (hadm.u1_le_t1 hu))
  have hC : AF.G.clopenPerfect = (M : Set ℕ) := clopenPerfect_eq hd hm hadm.d_mem AF
  have hU0 : AF.G.clopenSide false = (U0 : Set ℕ) := clopenSide_eq hd hm hadm AF false hdU0
  have hU1 : AF.G.clopenSide true = (U1 : Set ℕ) := clopenSide_eq hd hm hadm AF true hdU1
  have hT0 : AF.G.borelSide false = (T0 : Set ℕ) := borelSide_eq hd hm hadm AF false hdT0
  have hT1 : AF.G.borelSide true = (T1 : Set ℕ) := borelSide_eq hd hm hadm AF true hdT1
  have hB : AF.G.borelPerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) := by
    rw [AF.G.borelPerfect_eq_inter, hT0, hT1]
  have hBa0 : AF.G.baireSide false = (T0 : Set ℕ) := Set.Subset.antisymm
    (hT0 ▸ AF.G.baireSide_subset_borelSide false)
    (fun k hk => mem_baireSide_of_mem_T hd hm hadm AF false hk)
  have hBa1 : AF.G.baireSide true = (T1 : Set ℕ) := Set.Subset.antisymm
    (hT1 ▸ AF.G.baireSide_subset_borelSide true)
    (fun k hk => mem_baireSide_of_mem_T hd hm hadm AF true hk)
  have hBaP : AF.G.bairePerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) := Set.Subset.antisymm
    (hB ▸ AF.G.bairePerfect_subset_borelPerfect)
    (fun k ⟨hk0, hk1⟩ => mem_bairePerfect_of_mem_inter hd hm hadm AF hk0 hk1)
  exact ⟨V, inferInstance, inferInstance, inferInstance, AF.G,
    AF.hCantor, AF.hForest, AF.hRegular, AF.hMinimal, AF.hNoProb,
    hC, hU0, hU1, hT0, hT1, hB, hBa0, hBa1, hBaP, hp hm AF⟩

/-- **Theorem 1 (sufficiency)**: For every `d ≥ 3` and admissible five-tuple `(M, U₀, U₁, T₀, T₁)`,
there exists a minimal `d`-regular `(d+1)`-colored Cantor forest with no invariant probability on clopens whose six
spectra are `(M, U₀, U₁, T₀, T₁, T₀ ∩ T₁)`, with all Borel counts attained in Baire class 1! -/
theorem theorem1_sufficient {d : ℕ} (hd : 3 ≤ d)
    {M U0 U1 T0 T1 : AddSubmonoid ℕ} (hadm : AdmissibleFive d M U0 U1 T0 T1) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin (d + 1))),
      IsCantor V ∧ G.IsForest ∧ G.Regular d ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = (M : Set ℕ) ∧
      G.clopenSide false = (U0 : Set ℕ) ∧
      G.clopenSide true = (U1 : Set ℕ) ∧
      G.borelSide false = (T0 : Set ℕ) ∧
      G.borelSide true = (T1 : Set ℕ) ∧
      G.borelPerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) ∧
      G.baireSide false = (T0 : Set ℕ) ∧
      G.baireSide true = (T1 : Set ℕ) ∧
      G.bairePerfect = (T0 : Set ℕ) ∩ (T1 : Set ℕ) := by
  simpa only [and_true] using realize_with hd hadm (fun _ => True) (by intros; trivial)

/-- **Theorem 1 (Paper 3, §1.2)**: Complete iff characterization of the six spectra
`(C, C₀, C₁, B₀, B₁, B)` for `d`-regular bipartite Cantor graphs (`d ≥ 3`) with no invariant
probability on clopens. Necessity holds for every finite-color `d`-regular Cantor graph;
sufficiency (`theorem1_sufficient`) realizes every admissible tuple on a minimal `(d+1)`-colored
Cantor forest with Baire class 1 attainment of all Borel counts. -/
theorem theorem1 {d : ℕ} (hd : 3 ≤ d)
    (M U0 U1 T0 T1 : AddSubmonoid ℕ) (B : Set ℕ) :
    (∃ (V I : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
       (_ : Fintype I) (G : ColorGraph V I),
       IsCantor V ∧ G.Regular d ∧ ¬ G.HasInvariantProb ∧
       G.clopenPerfect = (M : Set ℕ) ∧
       G.clopenSide false = (U0 : Set ℕ) ∧
       G.clopenSide true = (U1 : Set ℕ) ∧
       G.borelSide false = (T0 : Set ℕ) ∧
       G.borelSide true = (T1 : Set ℕ) ∧
       G.borelPerfect = B) ↔
    (AdmissibleFive d M U0 U1 T0 T1 ∧ B = (T0 : Set ℕ) ∩ (T1 : Set ℕ)) := by
  constructor
  · rintro ⟨V, I, _, _, _, _, G, _, hreg, hno, hC, hU0, hU1, hT0, hT1, hB⟩
    obtain ⟨hadm, hB_eq⟩ := G.theorem1_necessary hreg (by omega) hno
    have hMeq : G.clopenPerfectMonoid = M := SetLike.ext' hC
    have hU0eq : G.clopenSideMonoid false = U0 := SetLike.ext' hU0
    have hU1eq : G.clopenSideMonoid true = U1 := SetLike.ext' hU1
    have hT0eq : G.borelSideMonoid false = T0 := SetLike.ext' hT0
    have hT1eq : G.borelSideMonoid true = T1 := SetLike.ext' hT1
    rw [hMeq, hU0eq, hU1eq, hT0eq, hT1eq] at hadm
    rw [hB, hT0, hT1] at hB_eq
    exact ⟨hadm, hB_eq⟩
  · rintro ⟨hadm, rfl⟩
    obtain ⟨V, _, _, _, G, hC, _, hR, _, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP, _, _, _⟩ :=
      theorem1_sufficient hd hadm
    exact ⟨V, Fin (d + 1), inferInstance, inferInstance, inferInstance, inferInstance, G,
      hC, hR, hNo, hCP, hCS0, hCS1, hBS0, hBS1, hBP⟩

end Theorem1
end Paper3
