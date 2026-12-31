import Paper3.ProbSeparation
import Paper3.CantorBernstein

/-!
# Paper 3, §2.3 & §2.4: Cofinite one-sided spectra, necessity of Theorems 1 & 8, and Corollary 3

Applies `exists_integer_coboundary` together with §2.1 trimming to prove cofiniteness of
`C₀(G)` and `C₁(G)` (`cofinite_clopenSide`), deduces the necessity directions of Theorem 1
(`theorem1_necessary`) and Theorem 8 (`theorem8_necessary`), and establishes the three-list
characterization algebra for **Corollary 3** (`AdmissibleThree`, `corollary3_necessary`,
`corollary3_lift`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] [Fintype I] (G : ColorGraph V I)


/-- **§2.3**: If `G` is `d`-regular (`d ≥ 1`) and has no invariant probability on clopens,
then both clopen one-sided spectra `C₀(G)` and `C₁(G)` are cofinite. -/
theorem cofinite_clopenSide {d : ℕ} (hd : G.Regular d) (hdpos : 0 < d)
    (hno : ¬ G.HasInvariantProb) (s : Bool) : IsNumericalSemigroup (G.clopenSideMonoid s) := by
  by_cases hV : Nonempty V
  · obtain ⟨a, havalid, halc, hsum0, hsum1, A, hA⟩ := G.exists_integer_coboundary hno
    let K0 : ℕ := d * ((d - 1) * A)
    have hsub : (G.clopenSideMonoid s : Set ℕ)ᶜ ⊆ Finset.range K0 := by
      intro k hk
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Finset.mem_range] at hk ⊢
      by_contra hge
      push Not at hge
      apply hk
      show k ∈ G.clopenSide s
      rw [G.mem_clopenSide_iff_load]
      let q : ℕ := k / d
      let r : ℕ := k % d
      have hqr : d * q + r = k := Nat.div_add_mod k d
      have hr_lt : r < d := Nat.mod_lt k hdpos
      have hq_ge : (d - 1) * A ≤ q := by
        have h1 : d * ((d - 1) * A) ≤ d * q + r := by omega
        have h2 : d * ((d - 1) * A) ≤ k := hge
        exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact h2)
      let sgn : ℤ := if s = false then 1 else -1
      let ℓ (x : V) (i : I) : ℕ :=
        if x ∈ G.active i then ((q : ℤ) + (r : ℤ) * (sgn * a x i)).toNat else 0
      have hnonneg : ∀ x i, (0 : ℤ) ≤ (q : ℤ) + (r : ℤ) * (sgn * a x i) := fun x i => by
        have ha_le : -(A : ℤ) ≤ sgn * a x i := by
          have habs := abs_le.mp (hA x i)
          cases s <;> simp [sgn] <;> omega
        have hr_le : (r : ℤ) ≤ ((d - 1 : ℕ) : ℤ) := by omega
        have hmul : -(((d - 1) * A : ℕ) : ℤ) ≤ (r : ℤ) * (sgn * a x i) := by
          have h1 : (r : ℤ) * (-(A : ℤ)) ≤ (r : ℤ) * (sgn * a x i) :=
            mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg r)
          have h2 : -(((d - 1) * A : ℕ) : ℤ) ≤ (r : ℤ) * (-(A : ℤ)) := by
            push_cast
            nlinarith
          exact h2.trans h1
        have hq' : (((d - 1) * A : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge
        linarith
      have hsum_int : ∀ x, ((∑ i : I, ℓ x i : ℕ) : ℤ) =
          (d : ℤ) * (q : ℤ) + (r : ℤ) * (sgn * ∑ i : I, a x i) := fun x => by
        push_cast
        have hterm : ∀ i : I, (ℓ x i : ℤ) =
            (G.unitLoad x i : ℤ) * (q : ℤ) + (r : ℤ) * (sgn * a x i) := fun i => by
          by_cases hact : x ∈ G.active i
          · simp only [ℓ, unitLoad, hact, ↓reduceIte, Nat.cast_one, one_mul]
            exact Int.toNat_of_nonneg (hnonneg x i)
          · simp [ℓ, unitLoad, hact, havalid.off x i hact]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have hu : ((∑ i : I, (G.unitLoad x i : ℤ))) = (d : ℤ) := by
          exact_mod_cast G.sum_unitLoad_eq hd x
        rw [hu]
      refine ⟨ℓ, ⟨⟨fun x i h => by simp [ℓ, h], fun x i h => by
          simp [ℓ, h, G.stays i x h, havalid.symm x i h]⟩, ?_, ?_⟩, ?_⟩
      · intro x hx
        have hsign : (1 : ℤ) ≤ sgn * ∑ i : I, a x i := by
          cases s
          · simp only [sgn, ↓reduceIte, one_mul]; exact hsum0 x hx
          · simp only [sgn, Bool.true_eq_false, ↓reduceIte, neg_one_mul]; linarith [hsum1 x hx]
        have hgeZ : (k : ℤ) ≤ ((∑ i : I, ℓ x i : ℕ) : ℤ) := by
          rw [hsum_int x]
          have hqrZ : (d : ℤ) * (q : ℤ) + (r : ℤ) = (k : ℤ) := by exact_mod_cast hqr
          nlinarith
        exact_mod_cast hgeZ
      · intro x hx
        have hsign : sgn * ∑ i : I, a x i ≤ -1 := by
          cases s
          · simp only [sgn, ↓reduceIte, one_mul]; exact hsum1 x hx
          · simp only [sgn, Bool.true_eq_false, ↓reduceIte, neg_one_mul]
            rw [Bool.not_true] at hx
            linarith [hsum0 x hx]
        have hleZ : ((∑ i : I, ℓ x i : ℕ) : ℤ) ≤ (k : ℤ) := by
          rw [hsum_int x]
          have hqrZ : (d : ℤ) * (q : ℤ) + (r : ℤ) = (k : ℤ) := by exact_mod_cast hqr
          nlinarith
        exact_mod_cast hleZ
      · apply locallyConstant_pi
        intro i
        exact locallyConstant_if (G.active_clopen i)
          (halc.comp fun v => ((q : ℤ) + (r : ℤ) * (sgn * v i)).toNat) (.const 0)
    exact (Finset.finite_toSet (Finset.range K0)).subset hsub
  · -- If `V` is empty, every `k` belongs to `clopenSide s`.
    have hemp : (G.clopenSideMonoid s : Set ℕ)ᶜ = ∅ := by
      ext k
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_not]
      show k ∈ G.clopenSide s
      refine ⟨fun x => (hV ⟨x⟩).elim, ⟨fun x => (hV ⟨x⟩).elim, fun x => (hV ⟨x⟩).elim⟩, ?_⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x; exact (hV ⟨x⟩).elim
    rw [IsNumericalSemigroup, hemp]; exact Set.finite_empty

/-- **Necessity in Theorem 8** (§9.1): valid for any `d`-regular `ColorGraph` (with or without
invariant probability). -/
theorem theorem8_necessary [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hd : G.Regular d) :
    AdmissibleFiveWeak d G.clopenPerfectMonoid (G.clopenSideMonoid false)
      (G.clopenSideMonoid true) (G.borelSideMonoid false) (G.borelSideMonoid true) where
  d_mem := G.degree_mem_clopenPerfect hd
  m_le_u0 := G.clopenPerfect_subset_clopenSide false
  m_le_u1 := G.clopenPerfect_subset_clopenSide true
  u0_le_t0 := G.clopenSide_subset_borelSide false
  u1_le_t1 := G.clopenSide_subset_borelSide true
  comp_u0 := fun _ hk => G.clopenSide_complement hd hk
  comp_u1 := fun _ hk => G.clopenSide_complement hd hk
  comp_t0 := fun _ hk => G.borelSide_complement hd hk
  comp_t1 := fun _ hk => G.borelSide_complement hd hk

/-- **Necessity in Theorem 1** (§1.2, §2.3): every `d`-regular graph (`d > 0`) with no invariant
probability on clopens has admissible five spectra `(C, C₀, C₁, B₀, B₁)` and `B = B₀ ∩ B₁`. -/
theorem theorem1_necessary [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hd : G.Regular d)
    (hdpos : 0 < d) (hno : ¬ G.HasInvariantProb) :
    AdmissibleFive d G.clopenPerfectMonoid (G.clopenSideMonoid false)
      (G.clopenSideMonoid true) (G.borelSideMonoid false) (G.borelSideMonoid true) ∧
    G.borelPerfect = G.borelSide false ∩ G.borelSide true := by
  have hw := G.theorem8_necessary hd
  have hu0 := G.cofinite_clopenSide hd hdpos hno false
  have hu1 := G.cofinite_clopenSide hd hdpos hno true
  refine ⟨{
    u0_cofin := hu0
    u1_cofin := hu1
    t0_cofin := hu0.subset (Set.compl_subset_compl.mpr hw.u0_le_t0)
    t1_cofin := hu1.subset (Set.compl_subset_compl.mpr hw.u1_le_t1)
    d_mem := hw.d_mem
    m_le_u0 := hw.m_le_u0
    m_le_u1 := hw.m_le_u1
    u0_le_t0 := hw.u0_le_t0
    u1_le_t1 := hw.u1_le_t1
    comp_u0 := hw.comp_u0
    comp_u1 := hw.comp_u1
    comp_t0 := hw.comp_t0
    comp_t1 := hw.comp_t1
  }, G.borelPerfect_eq_inter⟩

end ColorGraph

/-! ### §2.4: Corollary 3 (prescribing `(C, C₀, B) = (M, U, S)`) -/

/-- Admissibility condition for the triple `(C, C₀, B) = (M, U, S)` in Corollary 3 (§2.4). -/
structure AdmissibleThree (d : ℕ) (M U S : AddSubmonoid ℕ) : Prop where
  u_cofin : IsNumericalSemigroup U
  s_cofin : IsNumericalSemigroup S
  d_mem : d ∈ M
  m_le_u : M ≤ U
  m_le_s : M ≤ S
  comp : ∀ k ∈ U, (d - 1) * k ∈ S

/-- **Corollary 3 (necessity)** (§2.4): from any admissible five-tuple `(M, U₀, U₁, T₀, T₁)`,
the triple `(M, U₀, T₀ ⊓ T₁)` satisfies the conditions of Corollary 3. -/
theorem corollary3_necessary {d : ℕ} {M U0 U1 T0 T1 : AddSubmonoid ℕ}
    (h : AdmissibleFive d M U0 U1 T0 T1) :
    AdmissibleThree d M U0 (T0 ⊓ T1) where
  u_cofin := h.u0_cofin
  s_cofin := by
    have hEq : ((T0 ⊓ T1 : AddSubmonoid ℕ) : Set ℕ)ᶜ = (T0 : Set ℕ)ᶜ ∪ (T1 : Set ℕ)ᶜ := by
      ext k; simp
    rw [IsNumericalSemigroup, hEq]
    exact h.t0_cofin.union h.t1_cofin
  d_mem := h.d_mem
  m_le_u := h.m_le_u0
  m_le_s := le_inf (h.m_le_u0.trans h.u0_le_t0) (h.m_le_u1.trans h.u1_le_t1)
  comp := fun k hk => by
    refine ⟨?_, h.u1_le_t1 (h.comp_u0 k hk)⟩
    have hmul : (d - 1) • k ∈ U0 := U0.nsmul_mem hk (d - 1)
    exact h.u0_le_t0 (by simpa [smul_eq_mul] using hmul)

/-- **Corollary 3 (sufficiency algebra)** (§2.4): any admissible triple `(M, U, S)` lifts to
an admissible five-tuple `(M, U, U ⊓ S, U ⊔ S, S)` whose Borel intersection `(U ⊔ S) ⊓ S` is `S`. -/
theorem corollary3_lift {d : ℕ} {M U S : AddSubmonoid ℕ} (h : AdmissibleThree d M U S) :
    AdmissibleFive d M U (U ⊓ S) (U ⊔ S) S ∧ ((U ⊔ S) ⊓ S) = S := by
  have hsum : ∀ x, x ∈ U ⊔ S ↔ ∃ u ∈ U, ∃ s ∈ S, u + s = x := by
    intro x
    rw [AddSubmonoid.mem_sup]
  have hUS_cofin : IsNumericalSemigroup (U ⊔ S) :=
    h.s_cofin.subset (Set.compl_subset_compl.mpr fun _ hx => AddSubmonoid.mem_sup_right hx)
  have hUinfS_cofin : IsNumericalSemigroup (U ⊓ S) := by
    have hEq : ((U ⊓ S : AddSubmonoid ℕ) : Set ℕ)ᶜ = (U : Set ℕ)ᶜ ∪ (S : Set ℕ)ᶜ := by
      ext k; simp
    rw [IsNumericalSemigroup, hEq]
    exact h.u_cofin.union h.s_cofin
  refine ⟨{
    u0_cofin := h.u_cofin
    u1_cofin := hUinfS_cofin
    t0_cofin := hUS_cofin
    t1_cofin := h.s_cofin
    d_mem := h.d_mem
    m_le_u0 := h.m_le_u
    m_le_u1 := le_inf h.m_le_u h.m_le_s
    u0_le_t0 := le_sup_left
    u1_le_t1 := inf_le_right
    comp_u0 := fun k hk => ⟨by simpa [smul_eq_mul] using U.nsmul_mem hk (d - 1), h.comp k hk⟩
    comp_u1 := fun k hk => by simpa [smul_eq_mul] using U.nsmul_mem hk.1 (d - 1)
    comp_t0 := fun k hk => by
      obtain ⟨u, hu, s, hs, rfl⟩ := (hsum k).mp hk
      rw [mul_add]
      exact S.add_mem (h.comp u hu) (by simpa [smul_eq_mul] using S.nsmul_mem hs (d - 1))
    comp_t1 := fun k hk => AddSubmonoid.mem_sup_right (by simpa [smul_eq_mul] using S.nsmul_mem hk (d - 1))
  }, inf_eq_right.mpr le_sup_right⟩

end Paper3
