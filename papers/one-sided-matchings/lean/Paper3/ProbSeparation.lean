import Mathlib.Analysis.Convex.Topology
import Paper3.Loads

/-!
# Paper 3, §2.3: Compact probability space, convex separation, and integer coboundaries

- Compactness of finitely additive probabilities on clopens and finite-dimensional
  convex separation of `0` from the range of `(φ₁, ..., φ_N)` (§2.3).
- Locally constant integer coboundary `a(e)` whenever `¬ HasInvariantProb G` (§2.3).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] [Fintype I] (G : ColorGraph V I)
/-! ### Compactness of finitely additive probabilities on clopens (§2.3) -/

/-- The type of clopen subsets of `V`. -/
abbrev Clopen (V : Type*) [TopologicalSpace V] := {U : Set V // IsClopen U}

/-- Finitely additive probabilities on clopens embedded in `Clopen V → Set.Icc (0 : ℝ) 1`. -/
def probSpace (V : Type*) [TopologicalSpace V] : Set (Clopen V → Set.Icc (0 : ℝ) 1) :=
  {ν | (ν ⟨Set.univ, isClopen_univ⟩ : ℝ) = 1 ∧
       ∀ U W : Clopen V, Disjoint U.1 W.1 →
         (ν ⟨U.1 ∪ W.1, U.2.union W.2⟩ : ℝ) = (ν U : ℝ) + (ν W : ℝ)}

theorem isClosed_probSpace (V : Type*) [TopologicalSpace V] : IsClosed (probSpace V) := by
  have h1 : IsClosed {ν : Clopen V → Set.Icc (0 : ℝ) 1 |
      (ν ⟨Set.univ, isClopen_univ⟩ : ℝ) = 1} :=
    isClosed_eq (continuous_subtypeVal.comp (continuous_apply _)) continuous_const
  have h2 : IsClosed {ν : Clopen V → Set.Icc (0 : ℝ) 1 |
      ∀ U W : Clopen V, Disjoint U.1 W.1 →
        (ν ⟨U.1 ∪ W.1, U.2.union W.2⟩ : ℝ) = (ν U : ℝ) + (ν W : ℝ)} := by
    have hEq : {ν : Clopen V → Set.Icc (0 : ℝ) 1 |
        ∀ U W : Clopen V, Disjoint U.1 W.1 →
          (ν ⟨U.1 ∪ W.1, U.2.union W.2⟩ : ℝ) = (ν U : ℝ) + (ν W : ℝ)} =
        ⋂ (U : Clopen V) (W : Clopen V) (_ : Disjoint U.1 W.1),
          {ν | (ν ⟨U.1 ∪ W.1, U.2.union W.2⟩ : ℝ) = (ν U : ℝ) + (ν W : ℝ)} := by
      ext ν; simp
    rw [hEq]
    refine isClosed_iInter fun U => isClosed_iInter fun W => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_subtypeVal.comp (continuous_apply _))
      ((continuous_subtypeVal.comp (continuous_apply U)).add
        (continuous_subtypeVal.comp (continuous_apply W)))
  exact h1.inter h2

theorem isCompact_probSpace (V : Type*) [TopologicalSpace V] : IsCompact (probSpace V) :=
  (isClosed_probSpace V).isCompact

/-- Index type for invariance equations: pairs `(i, U)` with `U` clopen and `U ⊆ active i ∩ V₀`. -/
abbrev InvPair (G : ColorGraph V I) :=
  {p : I × Clopen V // p.2.1 ⊆ G.active p.1 ∩ G.sideSet false}

def InvPair.imageClopen {G : ColorGraph V I} (p : G.InvPair) : Clopen V :=
  ⟨G.turn p.1.1 '' p.1.2.1,
    ⟨(G.turn p.1.1).isClosedMap _ p.1.2.2.isClosed, (G.turn p.1.1).isOpenMap _ p.1.2.2.isOpen⟩⟩

omit [Fintype I] in
/-- When no invariant probability exists, already a finite list of invariance equations has
no solution in `probSpace V` (§2.3). -/
theorem exists_finite_infeasible (hno : ¬ G.HasInvariantProb) :
    ∃ (N : ℕ) (P : Fin N → G.InvPair),
      ∀ ν ∈ probSpace V, ∃ r : Fin N, (ν (P r).1.2 : ℝ) ≠ (ν (P r).imageClopen : ℝ) := by
  let S (p : G.InvPair) : Set (Clopen V → Set.Icc (0 : ℝ) 1) :=
    {ν | (ν p.1.2 : ℝ) = (ν p.imageClopen : ℝ)}
  have hS_closed : ∀ p : G.InvPair, IsClosed (S p) := fun p =>
    isClosed_eq (continuous_subtypeVal.comp (continuous_apply p.1.2))
      (continuous_subtypeVal.comp (continuous_apply p.imageClopen))
  have hemp : probSpace V ∩ ⋂ p : G.InvPair, S p = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ν ⟨hν, hinv⟩
    apply hno
    refine ⟨{
      val := fun U => if hU : IsClopen U then (ν ⟨U, hU⟩ : ℝ) else 0
      nonneg := fun U hU => by simp only [hU, ↓reduceDIte]; exact (ν ⟨U, hU⟩).2.1
      univ_one := by simp only [isClopen_univ, ↓reduceDIte]; exact hν.1
      add_disjoint := fun U W hU hW hd => by
        simp only [hU.union hW, hU, hW, ↓reduceDIte]
        exact hν.2 ⟨U, hU⟩ ⟨W, hW⟩ hd
      inv := fun i U hU hsub => by
        let p : G.InvPair := ⟨(i, ⟨U, hU⟩), hsub⟩
        have hcl : IsClopen (G.turn i '' U) := p.imageClopen.2
        simp only [hcl, hU, ↓reduceDIte]
        exact (Set.mem_iInter.mp hinv p).symm
    }⟩
  obtain ⟨F, hF⟩ := (isCompact_probSpace V).elim_finite_subfamily_closed S hS_closed
    (Set.disjoint_iff_inter_eq_empty.mpr hemp)
  let e := F.equivFin.symm
  refine ⟨F.card, fun r => (e r).1, fun ν hν => ?_⟩
  by_contra hall
  push Not at hall
  have hmem : ν ∈ ⋂ p ∈ F, S p := by
    refine Set.mem_iInter₂.mpr fun p hp => ?_
    have := hall (F.equivFin ⟨p, hp⟩)
    simpa [S, e] using this
  exact Set.disjoint_left.mp hF hν hmem
/-! ### Finite-dimensional separation & integer coboundary (§2.3) -/

/-- Closest-point strict separation from `0` for a finite set in `ℝ^N` whose convex hull avoids `0`. -/
theorem exists_pos_linear_of_zero_notMem_convexHull {N : ℕ} {S : Set (Fin N → ℝ)}
    (hSfin : S.Finite) (hSne : S.Nonempty) (hzero : (0 : Fin N → ℝ) ∉ convexHull ℝ S) :
    ∃ c : Fin N → ℤ, ∀ v ∈ S, (0 : ℝ) < ∑ r : Fin N, (c r : ℝ) * v r := by
  -- Work with Euclidean squared norm `normSq x = ∑ r, (x r)^2` on the compact convex set `K = convexHull ℝ S`.
  let K : Set (Fin N → ℝ) := convexHull ℝ S
  have hKcomp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) hSfin
  have hKconv : Convex ℝ K := convex_convexHull ℝ S
  have hKne : K.Nonempty := hSne.mono (subset_convexHull ℝ S)
  let normSq (x : Fin N → ℝ) : ℝ := ∑ r : Fin N, x r * x r
  have hcont : Continuous normSq := by
    have hsum : ∀ s : Finset (Fin N), Continuous (fun x : Fin N → ℝ => ∑ r ∈ s, x r * x r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h1 : Continuous (fun x : Fin N → ℝ => x a * x a) :=
          (continuous_apply a).mul (continuous_apply a)
        exact (h1.add ih).congr fun x => (Finset.sum_insert ha).symm
    exact hsum Finset.univ
  obtain ⟨p, hpK, hpmin⟩ := hKcomp.exists_isMinOn hKne hcont.continuousOn
  have hp_ne : p ≠ 0 := fun h => hzero (h ▸ hpK)
  have hp_pos : 0 < normSq p := by
    have hex : ∃ r, p r ≠ 0 := Function.ne_iff.mp hp_ne
    obtain ⟨r0, hr0⟩ := hex
    have hpos0 : 0 < p r0 * p r0 := mul_self_pos.mpr hr0
    have hnonneg : ∀ r ∈ Finset.univ, 0 ≤ p r * p r := fun r _ => mul_self_nonneg (p r)
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnonneg (Finset.mem_univ r0))
  -- For every `v ∈ K`, `∑ r, p r * v r ≥ normSq p > 0`.
  have hdot : ∀ v ∈ K, normSq p ≤ ∑ r : Fin N, p r * v r := by
    intro v hvK
    by_contra hlt
    push Not at hlt
    set δ := normSq p - ∑ r : Fin N, p r * v r
    have hδ : 0 < δ := by linarith
    set d := normSq (v - p)
    have hd : 0 ≤ d := Finset.sum_nonneg fun r _ => mul_self_nonneg _
    set t : ℝ := min 1 (δ / (d + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ δ / (d + 1) := min_le_right _ _
    have hcomb : (1 - t) • p + t • v ∈ K := hKconv hpK hvK (by linarith) ht_pos.le (by ring)
    have hge : normSq p ≤ normSq ((1 - t) • p + t • v) := hpmin hcomb
    have hexp : normSq ((1 - t) • p + t • v) = normSq p - 2 * t * δ + t ^ 2 * d := by
      simp only [normSq, δ, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hterm : ∀ r : Fin N,
          ((1 - t) * p r + t * v r) * ((1 - t) * p r + t * v r) =
            p r * p r - 2 * t * (p r * p r - p r * v r) + t ^ 2 * ((v r - p r) * (v r - p r)) := by
        intro r; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hexp] at hge
    have htd : t * d < δ := by
      have h1 : t * (d + 1) ≤ δ := (le_div_iff₀ (by linarith : (0 : ℝ) < d + 1)).mp ht_le2
      nlinarith
    nlinarith
  -- Perturb `p` to rationals `q : Fin N → ℚ` so `∑ r, q r * v r > 0` for all `v ∈ S`.
  have hSbound : ∃ B : ℝ, 0 < B ∧ ∀ v ∈ S, ∀ r : Fin N, |v r| ≤ B := by
    by_cases hN : N = 0
    · subst hN; exact ⟨1, zero_lt_one, fun _ _ r => r.elim0⟩
    · let F : Finset (Fin N → ℝ) := hSfin.toFinset
      let B : ℝ := 1 + ∑ v ∈ F, ∑ r : Fin N, |v r|
      refine ⟨B, ?_, ?_⟩
      · have hnn : 0 ≤ ∑ v ∈ F, ∑ r : Fin N, |v r| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      · intro v hv r
        have hvF : v ∈ F := hSfin.mem_toFinset.mpr hv
        have h1 : |v r| ≤ ∑ r' : Fin N, |v r'| :=
          Finset.single_le_sum (f := fun r' : Fin N => |v r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        have h2 : (∑ r' : Fin N, |v r'|) ≤ ∑ v' ∈ F, ∑ r' : Fin N, |v' r'| :=
          Finset.single_le_sum (f := fun v' => ∑ r' : Fin N, |v' r'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hvF
        linarith
  obtain ⟨B, hBpos, hB⟩ := hSbound
  let ε : ℝ := normSq p / (2 * ((N : ℝ) + 1) * B)
  have hεpos : 0 < ε := div_pos hp_pos (by positivity)
  have hrat : ∀ r : Fin N, ∃ q : ℚ, p r - ε < (q : ℝ) ∧ (q : ℝ) < p r + ε := fun r =>
    exists_rat_btwn (by linarith : p r - ε < p r + ε)
  choose q hq1 hq2 using hrat
  have hq_pos : ∀ v ∈ S, 0 < ∑ r : Fin N, (q r : ℝ) * v r := by
    intro v hv
    have h1 := hdot v (subset_convexHull ℝ S hv)
    have hdiff : |∑ r : Fin N, ((q r : ℝ) - p r) * v r| ≤ (N : ℝ) * (ε * B) := by
      calc |∑ r : Fin N, ((q r : ℝ) - p r) * v r|
          ≤ ∑ r : Fin N, |((q r : ℝ) - p r) * v r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin N, |(q r : ℝ) - p r| * |v r| := by simp_rw [abs_mul]
        _ ≤ ∑ r : Fin N, ε * B := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hqa : |(q r : ℝ) - p r| ≤ ε := abs_le.mpr ⟨by linarith [hq1 r], by linarith [hq2 r]⟩
            exact mul_le_mul hqa (hB v hv r) (abs_nonneg _) hεpos.le
        _ = (N : ℝ) * (ε * B) := by simp
    have hlt_half : (N : ℝ) * (ε * B) < normSq p := by
      have hden : 0 < 2 * ((N : ℝ) + 1) * B := by positivity
      have h1' : (N : ℝ) * (ε * B) = (N : ℝ) / (2 * ((N : ℝ) + 1)) * normSq p := by
        simp only [ε]; field_simp
      rw [h1']
      have hfrac : (N : ℝ) / (2 * ((N : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1))]
        linarith
      nlinarith
    have hsub : (∑ r : Fin N, (q r : ℝ) * v r) - (∑ r : Fin N, p r * v r) =
        ∑ r : Fin N, ((q r : ℝ) - p r) * v r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have habs := abs_le.mp hdiff
    linarith
  -- Clear denominators of `q : Fin N → ℚ` by multiplying by `D = ∏ r, (q r).den`.
  let D : ℕ := ∏ r : Fin N, (q r).den
  have hDpos : 0 < D := Finset.prod_pos fun r _ => (q r).pos
  let c (r : Fin N) : ℤ := (q r).num * ((D / (q r).den : ℕ) : ℤ)
  have hc_cast : ∀ r : Fin N, (c r : ℝ) = (D : ℝ) * (q r : ℝ) := fun r => by
    have hdvd : (q r).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hmul : ((q r).den : ℝ) * ((D / (q r).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hq_eq : (q r : ℝ) = ((q r).num : ℝ) / ((q r).den : ℝ) := Rat.cast_def (q r)
    have hden_ne : ((q r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q r).pos.ne'
    simp only [c, Int.cast_mul, Int.cast_natCast, hq_eq]
    field_simp
    rw [mul_assoc, mul_comm ((D / (q r).den : ℕ) : ℝ), hmul]
  refine ⟨c, fun v hv => ?_⟩
  have hsum : (∑ r : Fin N, (c r : ℝ) * v r) = (D : ℝ) * ∑ r : Fin N, (q r : ℝ) * v r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [hc_cast r]; ring
  rw [hsum]
  exact mul_pos (Nat.cast_pos.mpr hDpos) (hq_pos v hv)

/-- **§2.3**: If `G` is `d`-regular (`d > 0`) and admits no invariant probability on clopens,
then there is a locally constant integer edge weight `a` whose incident sum is `≥ 1` on side `0`
and `≤ -1` on side `1`. -/
theorem exists_integer_coboundary [Nonempty V] (hno : ¬ G.HasInvariantProb) :
    ∃ a : V → I → ℤ, G.ValidLoad a ∧ IsLocallyConstant a ∧
      (∀ x, G.side x = false → (1 : ℤ) ≤ ∑ i : I, a x i) ∧
      (∀ x, G.side x = true → ∑ i : I, a x i ≤ -1) ∧
      ∃ A : ℕ, ∀ x i, |a x i| ≤ (A : ℤ) := by
  obtain ⟨N, P, hP⟩ := G.exists_finite_infeasible hno
  let φInt (r : Fin N) (x : V) : ℤ :=
    (if x ∈ (P r).1.2.1 then (1 : ℤ) else 0) - (if x ∈ (P r).imageClopen.1 then (1 : ℤ) else 0)
  let vec (x : V) (r : Fin N) : ℝ := (φInt r x : ℝ)
  let S : Set (Fin N → ℝ) := Set.range vec
  have hSfin : S.Finite := by
    have hsub : S ⊆ Set.pi Set.univ fun _ : Fin N => ({(-1 : ℝ), 0, 1} : Set ℝ) := by
      rintro _ ⟨x, rfl⟩ r _
      simp only [vec, φInt]
      by_cases h1 : x ∈ (P r).1.2.1 <;> by_cases h2 : x ∈ (P r).imageClopen.1 <;> simp [h1, h2]
    exact (Set.Finite.pi fun _ => (Set.finite_singleton (-1 : ℝ)).union
      ((Set.finite_singleton 0).union (Set.finite_singleton 1))).subset hsub
  have hSne : S.Nonempty := ⟨vec (Classical.arbitrary V), ⟨Classical.arbitrary V, rfl⟩⟩
  have hzero : (0 : Fin N → ℝ) ∉ convexHull ℝ S := by
    intro h0
    rw [convexHull_eq] at h0
    obtain ⟨ι, t, w, z, hw0, hw1, hz, hsum⟩ := h0
    choose x hx using fun i : ι => hz i
    -- Note `hx i` needs `i ∈ t`; use a default outside `t`.
    let pt (i : ι) : V := if hi : i ∈ t then Classical.choose (hz i hi) else Classical.arbitrary V
    have hpt : ∀ i ∈ t, vec (pt i) = z i := fun i hi => by
      simp only [pt, hi, ↓reduceDIte]; exact Classical.choose_spec (hz i hi)
    -- Build the convex combination of Dirac masses in `probSpace V`.
    let νVal (U : Clopen V) : ℝ := ∑ i ∈ t, if pt i ∈ U.1 then w i else 0
    have hν_nonneg : ∀ U, 0 ≤ νVal U := fun U =>
      Finset.sum_nonneg fun i hi => by split_ifs; exact hw0 i hi; exact le_rfl
    have hν_le1 : ∀ U, νVal U ≤ 1 := fun U => by
      calc νVal U ≤ ∑ i ∈ t, w i := Finset.sum_le_sum fun i hi => by
            split_ifs; exact le_rfl; exact hw0 i hi
        _ = 1 := hw1
    let ν : Clopen V → Set.Icc (0 : ℝ) 1 := fun U => ⟨νVal U, hν_nonneg U, hν_le1 U⟩
    have hν_mem : ν ∈ probSpace V := by
      refine ⟨by simp [ν, νVal, hw1], fun U W hd => ?_⟩
      simp only [ν, νVal]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hU : pt i ∈ U.1
      · have hW : pt i ∉ W.1 := Set.disjoint_left.mp hd hU
        simp [hU, hW]
      · by_cases hW : pt i ∈ W.1 <;> simp [hU, hW]
    obtain ⟨r, hr⟩ := hP ν hν_mem
    apply hr
    have hdiff : (ν (P r).1.2 : ℝ) - (ν (P r).imageClopen : ℝ) = 0 := by
      have hcm := t.centerMass_eq_of_sum_1 z hw1
      rw [hcm] at hsum
      have h0r : (∑ i ∈ t, w i • z i) r = 0 := by rw [hsum]; rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0r
      have hrewrite : (ν (P r).1.2 : ℝ) - (ν (P r).imageClopen : ℝ) =
          ∑ i ∈ t, w i * z i r := by
        simp only [ν, νVal]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← hpt i hi]
        simp only [vec, φInt]
        by_cases h1 : pt i ∈ (P r).1.2.1 <;> by_cases h2 : pt i ∈ (P r).imageClopen.1 <;>
          simp [h1, h2]
      rw [hrewrite, h0r]
    linarith
  obtain ⟨c, hc⟩ := exists_pos_linear_of_zero_notMem_convexHull hSfin hSne hzero
  have hc_int : ∀ x : V, (1 : ℤ) ≤ ∑ r : Fin N, c r * φInt r x := by
    intro x
    have hreal : (0 : ℝ) < ((∑ r : Fin N, c r * φInt r x : ℤ) : ℝ) := by
      simpa [vec, S] using hc (vec x) ⟨x, rfl⟩
    have hint : (0 : ℤ) < ∑ r : Fin N, c r * φInt r x := by exact_mod_cast hreal
    omega
  -- Define the edge weight `a` on side 0 and extend symmetrically to side 1.
  let a0 (x : V) (i : I) : ℤ := ∑ r : Fin N, if (P r).1.1 = i ∧ x ∈ (P r).1.2.1 then c r else 0
  let a (x : V) (i : I) : ℤ :=
    if x ∈ G.active i then
      if G.side x = false then a0 x i else a0 (G.turn i x) i
    else 0
  have ha_valid : G.ValidLoad a := by
    refine ⟨fun x i h => by simp [a, h], fun x i h => ?_⟩
    have hact' : G.turn i x ∈ G.active i := G.stays i x h
    have hch := G.changes i x h
    by_cases hs : G.side x = false
    · have hs' : G.side (G.turn i x) ≠ false := by rw [hch, hs]; decide
      simp [a, h, hact', hs, hs', G.invol]
    · have hs1 : G.side x = true := by cases hx : G.side x <;> simp_all
      have hs' : G.side (G.turn i x) = false := by rw [hch, hs1]; rfl
      simp [a, h, hact', hs, hs']
  have ha0_lc : ∀ i, IsLocallyConstant (fun x => a0 x i) := fun i => by
    have hterm : ∀ r : Fin N, IsLocallyConstant
        (fun x => if (P r).1.1 = i ∧ x ∈ (P r).1.2.1 then c r else 0) := fun r => by
      by_cases hri : (P r).1.1 = i
      · simp only [hri, true_and]
        exact locallyConstant_if (P r).1.2.2 (.const (c r)) (.const 0)
      · simp only [hri, false_and, ↓reduceIte]
        exact .const 0
    have hpi := locallyConstant_pi (f := fun x (r : Fin N) =>
      if (P r).1.1 = i ∧ x ∈ (P r).1.2.1 then c r else 0) hterm
    exact hpi.comp fun f => ∑ r : Fin N, f r
  have ha_lc : IsLocallyConstant a := by
    apply locallyConstant_pi
    intro i
    have h1 := locallyConstant_if (G.isClopen_sideSet false) (ha0_lc i)
      ((ha0_lc i).comp_continuous (G.turn i).continuous)
    have h2 := locallyConstant_if (G.active_clopen i) h1 (.const 0)
    convert h2 using 1
    funext x
    by_cases hact : x ∈ G.active i <;> by_cases hs : G.side x = false <;>
      simp [a, sideSet, hact, hs]
  have hsum0 : ∀ x, G.side x = false → (1 : ℤ) ≤ ∑ i : I, a x i := by
    intro x hx
    have hEq : (∑ i : I, a x i) = ∑ r : Fin N, c r * φInt r x := by
      have h1 : ∀ i : I, a x i = ∑ r : Fin N, if (P r).1.1 = i ∧ x ∈ (P r).1.2.1 then c r else 0 := by
        intro i
        by_cases hact : x ∈ G.active i
        · simp [a, a0, hact, hx]
        · simp only [a, hact, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          split_ifs with hcond
          · exact (hact (hcond.1 ▸ ((P r).2 hcond.2).1)).elim
          · rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnotImg : x ∉ (P r).imageClopen.1 := by
        rintro ⟨y, hy, rfl⟩
        have hy' := (P r).2 hy
        have hch := G.changes (P r).1.1 y hy'.1
        have hsy : G.side y = false := hy'.2
        rw [hsy] at hch
        rw [hch] at hx
        cases hx
      by_cases hmem : x ∈ (P r).1.2.1
      · simp [φInt, hmem, hnotImg]
      · simp [φInt, hmem, hnotImg]
    rw [hEq]
    exact hc_int x
  have hsum1 : ∀ x, G.side x = true → ∑ i : I, a x i ≤ -1 := by
    intro x hx
    have hEq : (∑ i : I, a x i) = -(∑ r : Fin N, c r * φInt r x) := by
      have h1 : ∀ i : I, a x i = ∑ r : Fin N,
          if (P r).1.1 = i ∧ x ∈ (P r).imageClopen.1 then c r else 0 := by
        intro i
        have hxf : G.side x ≠ false := by simp [hx]
        by_cases hact : x ∈ G.active i
        · have ha_eq : a x i = a0 (G.turn i x) i := by simp [a, hact, hxf]
          rw [ha_eq]
          simp only [a0]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hri : (P r).1.1 = i
          · subst hri
            have hiff : G.turn (P r).1.1 x ∈ (P r).1.2.1 ↔ x ∈ (P r).imageClopen.1 := by
              constructor
              · intro hm; exact ⟨G.turn (P r).1.1 x, hm, G.invol _ _⟩
              · rintro ⟨y, hy, rfl⟩; rwa [G.invol]
            simp [InvPair.imageClopen, hiff]
          · simp [hri]
        · simp only [a, hact, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          split_ifs with hcond
          · rcases hcond.2 with ⟨y, hy, rfl⟩
            have hyact : y ∈ G.active (P r).1.1 := ((P r).2 hy).1
            exact (hact (hcond.1 ▸ G.stays (P r).1.1 y hyact)).elim
          · rfl
      simp_rw [h1]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnotU : x ∉ (P r).1.2.1 := fun hm => by
        have hs0 : G.side x = false := ((P r).2 hm).2
        rw [hx] at hs0; cases hs0
      by_cases hmem : x ∈ (P r).imageClopen.1
      · simp [φInt, hnotU, hmem]
      · simp [φInt, hnotU, hmem]
    rw [hEq]
    linarith [hc_int x]
  refine ⟨a, ha_valid, ha_lc, hsum0, hsum1, ∑ r : Fin N, (c r).natAbs, fun x i => ?_⟩
  have ha0_abs : ∀ y, |a0 y i| ≤ ((∑ r : Fin N, (c r).natAbs : ℕ) : ℤ) := fun y => by
    calc |a0 y i| ≤ ∑ r : Fin N, |if (P r).1.1 = i ∧ y ∈ (P r).1.2.1 then c r else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin N, |c r| := Finset.sum_le_sum fun r _ => by split_ifs <;> simp
      _ = ((∑ r : Fin N, (c r).natAbs : ℕ) : ℤ) := by push_cast; rfl
  simp only [a]
  split_ifs
  · exact ha0_abs x
  · exact ha0_abs (G.turn i x)
  · simp only [abs_zero]; exact Nat.cast_nonneg _

end ColorGraph
end Paper3
