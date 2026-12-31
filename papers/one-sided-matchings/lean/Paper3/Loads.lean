import Paper3.BlockMatchings

/-!
# Paper 3, §2.1: Load characterizations of spectra, Lemma 2 (complement), and additive monoids

Proves the load characterizations of all six spectra (plus Baire class 1), **Lemma 2**
(the complement rule preserving per-edge load bounds and regularity), and the additive
submonoid structure of each spectrum containing `d`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] [Fintype I] (G : ColorGraph V I)

/-! ### Load characterizations of all six spectra (plus Baire class 1) -/

/-- On a nonempty `d`-regular graph, any `k`-copy covering load bounded by `c` satisfies `k ≤ d * c`
(so `d * c - k` in Lemma 2 is exact without natural-number truncation). -/
theorem le_mul_of_coversLoad {d s k c} [Nonempty V] (hreg : G.Regular d) {ℓ : V → I → ℕ}
    (hcov : G.CoversLoad s k ℓ) (hle : ∀ x i, ℓ x i ≤ c)
    (hne : ∃ x : V, G.side x = s) : k ≤ d * c := by
  obtain ⟨x, hx⟩ := hne
  calc k ≤ ∑ i : I, ℓ x i := hcov.source x hx
    _ = ∑ i ∈ Finset.univ.filter fun i : I => x ∈ G.active i, ℓ x i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => x ∈ G.active i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : I => ¬ x ∈ G.active i), ℓ x i = 0 :=
        Finset.sum_eq_zero fun i hi => hcov.off x i (Finset.mem_filter.mp hi).2
      rw [h0, add_zero]
    _ ≤ ∑ _i ∈ Finset.univ.filter fun i : I => x ∈ G.active i, c :=
      Finset.sum_le_sum fun i _ => hle x i
    _ = d * c := by rw [Finset.sum_const, hreg x, smul_eq_mul]

/-- Characterization of clopen one-sided coverage by locally constant covering loads (§2.1). -/
theorem mem_clopenSide_iff_load (s : Bool) (k : ℕ) :
    k ∈ G.clopenSide s ↔ ∃ ℓ, G.CoversLoad s k ℓ ∧ IsLocallyConstant ℓ := by
  constructor
  · rintro ⟨inst, hc, hlc⟩
    exact ⟨loadOfInst inst, G.loadOfInst_coversLoad hc, loadOfInst_lc hlc⟩
  · rintro ⟨ℓ, hc, hlc⟩
    let ℓ' := G.trimLoad s k ℓ
    refine ⟨G.instOfLoad k ℓ', ⟨G.instOfLoad_isMatching (G.trimLoad_valid s k hc.toValidLoad)
      (G.trimLoad_sum_le hc), fun x r hx =>
      G.instOfLoad_isSome_of_sum_eq (G.trimLoad_valid s k hc.toValidLoad)
        (G.trimLoad_sum_le hc) (G.trimLoad_source_eq hc hx) r⟩,
      G.instOfLoad_lc k (G.trimLoad_lc s k hlc)⟩

theorem mem_clopenPerfect_iff_load (k : ℕ) :
    k ∈ G.clopenPerfect ↔ ∃ ℓ, G.PerfectLoad k ℓ ∧ IsLocallyConstant ℓ := by
  constructor
  · rintro ⟨inst, hp, hlc⟩
    exact ⟨loadOfInst inst, G.loadOfInst_perfectLoad hp, loadOfInst_lc hlc⟩
  · rintro ⟨ℓ, hp, hlc⟩
    refine ⟨G.instOfLoad k ℓ, ⟨G.instOfLoad_isMatching hp.toValidLoad (fun x => (hp.total x).le),
      fun x r => G.instOfLoad_isSome_of_sum_eq hp.toValidLoad (fun y => (hp.total y).le) (hp.total x) r⟩,
      G.instOfLoad_lc k hlc⟩

theorem mem_borelSide_iff_load [MeasurableSpace V] [BorelSpace V] (s : Bool) (k : ℕ) :
    k ∈ G.borelSide s ↔ ∃ ℓ, G.CoversLoad s k ℓ ∧ IsBorelMap ℓ := by
  constructor
  · rintro ⟨inst, hc, hb⟩
    exact ⟨loadOfInst inst, G.loadOfInst_coversLoad hc, loadOfInst_borel hb⟩
  · rintro ⟨ℓ, hc, hb⟩
    let ℓ' := G.trimLoad s k ℓ
    refine ⟨G.instOfLoad k ℓ', ⟨G.instOfLoad_isMatching (G.trimLoad_valid s k hc.toValidLoad)
      (G.trimLoad_sum_le hc), fun x r hx =>
      G.instOfLoad_isSome_of_sum_eq (G.trimLoad_valid s k hc.toValidLoad)
        (G.trimLoad_sum_le hc) (G.trimLoad_source_eq hc hx) r⟩,
      G.instOfLoad_borel k (G.trimLoad_borel s k hb)⟩

theorem mem_borelPerfect_iff_load [MeasurableSpace V] [BorelSpace V] (k : ℕ) :
    k ∈ G.borelPerfect ↔ ∃ ℓ, G.PerfectLoad k ℓ ∧ IsBorelMap ℓ := by
  constructor
  · rintro ⟨inst, hp, hb⟩
    exact ⟨loadOfInst inst, G.loadOfInst_perfectLoad hp, loadOfInst_borel hb⟩
  · rintro ⟨ℓ, hp, hb⟩
    refine ⟨G.instOfLoad k ℓ, ⟨G.instOfLoad_isMatching hp.toValidLoad (fun x => (hp.total x).le),
      fun x r => G.instOfLoad_isSome_of_sum_eq hp.toValidLoad (fun y => (hp.total y).le) (hp.total x) r⟩,
      G.instOfLoad_borel k hb⟩

theorem mem_baireSide_iff_load (s : Bool) (k : ℕ) :
    k ∈ G.baireSide s ↔ ∃ ℓ, G.CoversLoad s k ℓ ∧ BaireOne ℓ := by
  constructor
  · rintro ⟨inst, hc, hb⟩
    exact ⟨loadOfInst inst, G.loadOfInst_coversLoad hc, loadOfInst_baire hb⟩
  · rintro ⟨ℓ, hc, hb⟩
    let ℓ' := G.trimLoad s k ℓ
    refine ⟨G.instOfLoad k ℓ', ⟨G.instOfLoad_isMatching (G.trimLoad_valid s k hc.toValidLoad)
      (G.trimLoad_sum_le hc), fun x r hx =>
      G.instOfLoad_isSome_of_sum_eq (G.trimLoad_valid s k hc.toValidLoad)
        (G.trimLoad_sum_le hc) (G.trimLoad_source_eq hc hx) r⟩,
      G.instOfLoad_baire k (G.trimLoad_baire s k hb)⟩

theorem mem_bairePerfect_iff_load (k : ℕ) :
    k ∈ G.bairePerfect ↔ ∃ ℓ, G.PerfectLoad k ℓ ∧ BaireOne ℓ := by
  constructor
  · rintro ⟨inst, hp, hb⟩
    exact ⟨loadOfInst inst, G.loadOfInst_perfectLoad hp, loadOfInst_baire hb⟩
  · rintro ⟨ℓ, hp, hb⟩
    refine ⟨G.instOfLoad k ℓ, ⟨G.instOfLoad_isMatching hp.toValidLoad (fun x => (hp.total x).le),
      fun x r => G.instOfLoad_isSome_of_sum_eq hp.toValidLoad (fun y => (hp.total y).le) (hp.total x) r⟩,
      G.instOfLoad_baire k hb⟩

/-! ### Lemma 2: The complement rule (§2.1) -/

/-- Complement load `c - ℓ(e)` on active edges, `0` off active edges. -/
def compLoad (c : ℕ) (ℓ : V → I → ℕ) (x : V) (i : I) : ℕ :=
  if x ∈ G.active i then c - ℓ x i else 0

omit [Fintype I] in
theorem compLoad_valid (c : ℕ) {ℓ : V → I → ℕ} (hv : G.ValidLoad ℓ) :
    G.ValidLoad (G.compLoad c ℓ) := by
  refine ⟨fun x i h => by simp [compLoad, h], fun x i h => ?_⟩
  simp [compLoad, h, G.stays i x h, hv.symm x i h]

omit [Fintype I] in
theorem compLoad_le (c : ℕ) (ℓ : V → I → ℕ) (x : V) (i : I) : G.compLoad c ℓ x i ≤ c := by
  simp only [compLoad]; split_ifs <;> omega

theorem sum_compLoad {d c : ℕ} (hd : G.Regular d) {ℓ : V → I → ℕ}
    (hv : G.ValidLoad ℓ) (hle : ∀ x i, ℓ x i ≤ c) (x : V) :
    ∑ i : I, G.compLoad c ℓ x i + ∑ i : I, ℓ x i = d * c := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : I, G.compLoad c ℓ x i + ℓ x i = G.unitLoad x i * c := by
    intro i
    by_cases h : x ∈ G.active i
    · simp only [compLoad, unitLoad, ite_eq_left h]
      have := hle x i
      omega
    · simp [compLoad, unitLoad, h, hv.off x i h]
  simp_rw [hterm, ← Finset.sum_mul, G.sum_unitLoad_eq hd x]

/-- **Lemma 2 (complement)** at the level of loads: if `ℓ` covers side `s` on `k` copies with
each load `≤ c`, then `trimLoad (!s) (d * c - k) (compLoad c ℓ)` covers side `!s` on `d * c - k`
copies with each load `≤ c`, preserving `IsLocallyConstant`, `IsBorelMap`, and `BaireOne`. -/
theorem lemma2_complement_load {d : ℕ} (hd : G.Regular d) {s : Bool} {k c : ℕ}
    {ℓ : V → I → ℕ} (hc : G.CoversLoad s k ℓ) (hle : ∀ x i, ℓ x i ≤ c) :
    let ℓ' := G.trimLoad (!s) (d * c - k) (G.compLoad c ℓ)
    G.CoversLoad (!s) (d * c - k) ℓ' ∧ (∀ x i, ℓ' x i ≤ c) := by
  have hcomp_cov : G.CoversLoad (!s) (d * c - k) (G.compLoad c ℓ) := by
    refine ⟨G.compLoad_valid c hc.toValidLoad, ?_, ?_⟩
    · intro x hx
      have htot := G.sum_compLoad hd hc.toValidLoad hle x
      have htar := hc.target x hx
      omega
    · intro x hx
      rw [Bool.not_not] at hx
      have htot := G.sum_compLoad hd hc.toValidLoad hle x
      have hsrc := hc.source x hx
      omega
  refine ⟨⟨G.trimLoad_valid (!s) _ hcomp_cov.toValidLoad,
    fun x hx => (G.trimLoad_source_eq hcomp_cov hx).ge,
    fun x hx => G.trimLoad_target_le hcomp_cov hx⟩,
    fun x i => (G.trimLoad_le (!s) _ hcomp_cov.toValidLoad x i).trans (G.compLoad_le c ℓ x i)⟩

/-- Each copy using a color lies in the block allocated to that color. -/
theorem loadOfInst_instOfLoad_le (k : ℕ) (ℓ : V → I → ℕ) (x : V) (i : I) :
    loadOfInst (G.instOfLoad k ℓ) x i ≤ ℓ x i := by
  let e := (Fintype.equivFin I).symm
  have hsub : (Finset.univ.filter fun r : Fin k => ((G.instOfLoad k ℓ) x r).map Prod.fst = some i) ⊆
      Finset.univ.filter fun r : Fin k =>
        prefixSum (fun a => ℓ x (e a)) (e.symm i) ≤ r.val ∧
        r.val < prefixSum (fun a => ℓ x (e a)) (e.symm i) + ℓ x i := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    change (blockInstAt k (ℓ x) (fun a => ℓ (G.turn a x)) r).map Prod.fst = some i at hr
    unfold blockInstAt at hr
    by_cases hex : ∃ j : Fin (Fintype.card I),
        prefixSum (fun a => ℓ x (e a)) j ≤ r.val ∧
        r.val < prefixSum (fun a => ℓ x (e a)) j + ℓ x (e j)
    · rw [dite_eq_left hex] at hr
      dsimp only at hr
      set j := Classical.choose hex
      have hspec : prefixSum (fun a => ℓ x (e a)) j ≤ r.val ∧
          r.val < prefixSum (fun a => ℓ x (e a)) j + ℓ x (e j) := Classical.choose_spec hex
      by_cases ht : prefixSum (fun a => ℓ (G.turn (e j) x) (e a)) j +
          (r.val - prefixSum (fun a => ℓ x (e a)) j) < k
      · rw [dite_eq_left ht] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        have hje : j = e.symm i := by rw [← hr]; simp [e]
        rw [hje] at hspec
        simpa [e] using hspec
      · rw [dite_eq_right ht] at hr; simp at hr
    · rw [dite_eq_right hex] at hr; simp at hr
  calc loadOfInst (G.instOfLoad k ℓ) x i
      ≤ (Finset.univ.filter fun r : Fin k =>
          prefixSum (fun a => ℓ x (e a)) (e.symm i) ≤ r.val ∧
          r.val < prefixSum (fun a => ℓ x (e a)) (e.symm i) + ℓ x i).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Ico (prefixSum (fun a => ℓ x (e a)) (e.symm i))
          (prefixSum (fun a => ℓ x (e a)) (e.symm i) + ℓ x i)).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun r hr => ?_) (fun a _ b _ h => Fin.ext h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico] at hr ⊢
        exact hr
    _ = ℓ x i := by simp

/-- A single block matching works for each regularity class.
Its edge bound follows from the length of the corresponding block. -/
theorem complement_blocks {d : ℕ} (hd : G.Regular d) {s : Bool} {k c : ℕ}
    {inst : Inst V I k} (hc : G.CoversSide s k inst)
    (hle : ∀ x i, loadOfInst inst x i ≤ c) :
    let ℓ' := G.trimLoad (!s) (d * c - k) (G.compLoad c (loadOfInst inst))
    let inst' := G.instOfLoad (d * c - k) ℓ'
    G.CoversSide (!s) (d * c - k) inst' ∧ ∀ x i, loadOfInst inst' x i ≤ c := by
  have hcov := G.loadOfInst_coversLoad hc
  obtain ⟨hcov', hle'⟩ := G.lemma2_complement_load hd hcov hle
  let ℓ' := G.trimLoad (!s) (d * c - k) (G.compLoad c (loadOfInst inst))
  have hcomp_cov : G.CoversLoad (!s) (d * c - k) (G.compLoad c (loadOfInst inst)) := by
    refine ⟨G.compLoad_valid c hcov.toValidLoad, ?_, ?_⟩
    · intro x hx
      have htot := G.sum_compLoad hd hcov.toValidLoad hle x
      have htar := hcov.target x hx; omega
    · intro x hx
      rw [Bool.not_not] at hx
      have htot := G.sum_compLoad hd hcov.toValidLoad hle x
      have hsrc := hcov.source x hx; omega
  exact ⟨⟨G.instOfLoad_isMatching hcov'.toValidLoad (G.trimLoad_sum_le hcomp_cov),
    fun x r hx => G.instOfLoad_isSome_of_sum_eq hcov'.toValidLoad
      (G.trimLoad_sum_le hcomp_cov) (G.trimLoad_source_eq hcomp_cov hx) r⟩,
    fun x i => (G.loadOfInst_instOfLoad_le _ ℓ' x i).trans (hle' x i)⟩

/-- Complementing on active edges preserves locally constant loads (§2.1). -/
theorem compLoad_lc (c : ℕ) {ℓ : V → I → ℕ} (hl : IsLocallyConstant ℓ) :
    IsLocallyConstant (G.compLoad c ℓ) :=
  locallyConstant_pi fun i =>
    locallyConstant_if (G.active_clopen i) (hl.comp fun v => c - v i) (.const 0)

/-- Complementing on active edges preserves Borel loads (§2.1). -/
theorem compLoad_borel [MeasurableSpace V] [BorelSpace V] (c : ℕ)
    {ℓ : V → I → ℕ} (hl : IsBorelMap ℓ) : IsBorelMap (G.compLoad c ℓ) := by
  apply isBorelMap_pi
  intro i a
  have hA : MeasurableSet (G.active i) := (G.active_clopen i).isOpen.measurableSet
  have h1 : IsBorelMap (fun x => c - ℓ x i) := hl.comp_of_lc fun v => c - v i
  have hpre : (fun x => G.compLoad c ℓ x i) ⁻¹' {a} =
      (G.active i ∩ (fun x => c - ℓ x i) ⁻¹' {a}) ∪
      ((G.active i)ᶜ ∩ if (0 : ℕ) = a then Set.univ else ∅) := by
    ext x; by_cases hx : x ∈ G.active i <;> simp [compLoad, hx]
  rw [hpre]
  refine (hA.inter (h1 a)).union (hA.compl.inter ?_)
  split_ifs <;> simp

/-- Complementing on active edges preserves Baire class one loads (§2.1). -/
theorem compLoad_baire (c : ℕ) {ℓ : V → I → ℕ} (hl : BaireOne ℓ) :
    BaireOne (G.compLoad c ℓ) := by
  obtain ⟨u, hu, ht⟩ := hl
  refine ⟨fun n => G.compLoad c (u n), fun n => G.compLoad_lc c (hu n), fun x => ?_⟩
  filter_upwards [ht x] with n hn
  exact congrArg (fun z : I → ℕ => fun i => if x ∈ G.active i then c - z i else 0) hn

/-- **Lemma 2 (complement)** for clopen matchings (§2.1). -/
theorem lemma2_complement_clopen {d : ℕ} (hd : G.Regular d) {s : Bool} {k c : ℕ}
    {inst : Inst V I k} (hc : G.CoversSide s k inst) (hlc : IsLocallyConstant inst)
    (hle : ∀ x i, loadOfInst inst x i ≤ c) :
    ∃ inst' : Inst V I (d * c - k), G.CoversSide (!s) (d * c - k) inst' ∧
      IsLocallyConstant inst' ∧ ∀ x i, loadOfInst inst' x i ≤ c := by
  obtain ⟨h, hb⟩ := G.complement_blocks hd hc hle
  exact ⟨_, h, G.instOfLoad_lc _ (G.trimLoad_lc _ _ (G.compLoad_lc c (loadOfInst_lc hlc))), hb⟩

/-- Lemma 2 for Borel instructions, retaining the load bound on each used edge. -/
theorem lemma2_complement_borel_bounded [MeasurableSpace V] [BorelSpace V] {d : ℕ}
    (hd : G.Regular d) {s : Bool} {k c : ℕ} {inst : Inst V I k}
    (hc : G.CoversSide s k inst) (hb : IsBorelMap inst)
    (hle : ∀ x i, loadOfInst inst x i ≤ c) :
    ∃ inst' : Inst V I (d * c - k), G.CoversSide (!s) (d * c - k) inst' ∧
      IsBorelMap inst' ∧ ∀ x i, loadOfInst inst' x i ≤ c := by
  obtain ⟨h, hle'⟩ := G.complement_blocks hd hc hle
  exact ⟨_, h, G.instOfLoad_borel _ (G.trimLoad_borel _ _ (G.compLoad_borel c (loadOfInst_borel hb))), hle'⟩

/-- Lemma 2 for Baire class one instructions, retaining the load bound on each used edge. -/
theorem lemma2_complement_baire_bounded {d : ℕ}
    (hd : G.Regular d) {s : Bool} {k c : ℕ} {inst : Inst V I k}
    (hc : G.CoversSide s k inst) (hb : BaireOne inst)
    (hle : ∀ x i, loadOfInst inst x i ≤ c) :
    ∃ inst' : Inst V I (d * c - k), G.CoversSide (!s) (d * c - k) inst' ∧
      BaireOne inst' ∧ ∀ x i, loadOfInst inst' x i ≤ c := by
  obtain ⟨h, hle'⟩ := G.complement_blocks hd hc hle
  exact ⟨_, h, G.instOfLoad_baire _ (G.trimLoad_baire _ _ (G.compLoad_baire c (loadOfInst_baire hb))), hle'⟩

/-- Lemma 2 (§2.1) on the Cantor graph of §1.1. The complementary count is nonnegative,
and the same block matching respects the edge bound and all three regularity classes. -/
theorem lemma2 [MeasurableSpace V] [BorelSpace V] (hC : IsCantor V) {d : ℕ}
    (hd : 3 ≤ d) (hreg : G.Regular d) {s : Bool} {k c : ℕ} {inst : Inst V I k}
    (hc : G.CoversSide s k inst) (hle : ∀ x i, loadOfInst inst x i ≤ c) :
    k ≤ d * c ∧ ∃ inst' : Inst V I (d * c - k),
      G.CoversSide (!s) (d * c - k) inst' ∧ (∀ x i, loadOfInst inst' x i ≤ c) ∧
      (IsLocallyConstant inst → IsLocallyConstant inst') ∧
      (IsBorelMap inst → IsBorelMap inst') ∧ (BaireOne inst → BaireOne inst') := by
  have : Nonempty V := hC.nonempty
  have hsource : ∃ x, G.side x = s := by
    obtain ⟨v⟩ := hC.nonempty
    by_cases h : G.side v = s
    · exact ⟨v, h⟩
    have hp : 0 < (Finset.univ.filter fun i => v ∈ G.active i).card := by
      rw [hreg v]
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
    refine ⟨G.turn i v, ?_⟩
    rw [G.changes i v (Finset.mem_filter.mp hi).2]
    revert h
    cases G.side v <;> cases s <;> simp
  have hcount := G.le_mul_of_coversLoad hreg (G.loadOfInst_coversLoad hc) hle hsource
  obtain ⟨hcov, hbound⟩ := G.complement_blocks hreg hc hle
  refine ⟨hcount, _, hcov, hbound, ?_, ?_, ?_⟩
  · exact fun h => G.instOfLoad_lc _ (G.trimLoad_lc _ _ (G.compLoad_lc c (loadOfInst_lc h)))
  · exact fun h => G.instOfLoad_borel _ (G.trimLoad_borel _ _ (G.compLoad_borel c (loadOfInst_borel h)))
  · exact fun h => G.instOfLoad_baire _ (G.trimLoad_baire _ _ (G.compLoad_baire c (loadOfInst_baire h)))

/-- **Lemma 2 (complement)** for Borel matchings (§2.1). -/
theorem lemma2_complement_borel [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hd : G.Regular d)
    {s : Bool} {k c : ℕ} {inst : Inst V I k} (hc : G.CoversSide s k inst) (hb : IsBorelMap inst)
    (hle : ∀ x i, loadOfInst inst x i ≤ c) :
    d * c - k ∈ G.borelSide (!s) := by
  obtain ⟨inst',hc',hb',_⟩ := G.lemma2_complement_borel_bounded hd hc hb hle
  exact ⟨inst',hc',hb'⟩

/-- Complement rule `(d - 1) * k ∈ C_{!s}` for `k ∈ C_s` (§1.2, §2.1). -/
theorem clopenSide_complement {d : ℕ} (hd : G.Regular d) {s : Bool} {k : ℕ}
    (hk : k ∈ G.clopenSide s) : (d - 1) * k ∈ G.clopenSide (!s) := by
  obtain ⟨inst, hc, hlc⟩ := hk
  obtain ⟨inst', hc', hlc', _⟩ := G.lemma2_complement_clopen hd hc hlc (loadOfInst_le inst)
  have heq : d * k - k = (d - 1) * k := by
    rw [Nat.sub_mul, one_mul]
  rw [← heq]
  exact ⟨inst', hc', hlc'⟩

/-- Complement rule `(d - 1) * k ∈ B_{!s}` for `k ∈ B_s` (§1.2, §2.1). -/
theorem borelSide_complement [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hd : G.Regular d)
    {s : Bool} {k : ℕ} (hk : k ∈ G.borelSide s) : (d - 1) * k ∈ G.borelSide (!s) := by
  obtain ⟨inst, hc, hb⟩ := hk
  have h := G.lemma2_complement_borel hd hc hb (loadOfInst_le inst)
  have heq : d * k - k = (d - 1) * k := by rw [Nat.sub_mul, one_mul]
  rwa [heq] at h

/-! ### Additive submonoid structures for all six spectra (§1.2, §2.3) -/

omit [TopologicalSpace V] in
theorem add_isBorelMap [MeasurableSpace V] {f g : V → I → ℕ}
    (hf : IsBorelMap f) (hg : IsBorelMap g) : IsBorelMap (f + g) := by
  have hpair : IsBorelMap (fun x => (f x, g x)) := by
    rintro ⟨u, v⟩
    have hpre : (fun x => (f x, g x)) ⁻¹' {(u, v)} = (f ⁻¹' {u}) ∩ (g ⁻¹' {v}) := by ext x; simp
    rw [hpre]
    exact (hf u).inter (hg v)
  exact hpair.comp_of_lc fun p => p.1 + p.2

/-- `C(G)` as an additive submonoid of `ℕ`. -/
def clopenPerfectMonoid : AddSubmonoid ℕ where
  carrier := G.clopenPerfect
  zero_mem' := by
    rw [G.mem_clopenPerfect_iff_load]
    exact ⟨0, ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp⟩, .const 0⟩
  add_mem' := by
    intro a b ha hb
    rw [G.mem_clopenPerfect_iff_load] at ha hb ⊢
    obtain ⟨f, hf, hlf⟩ := ha
    obtain ⟨g, hg, hlg⟩ := hb
    exact ⟨f + g, ⟨⟨fun x i h => by simp [hf.off x i h, hg.off x i h],
      fun x i h => by simp [hf.symm x i h, hg.symm x i h]⟩,
      fun x => by simp [Finset.sum_add_distrib, hf.total, hg.total]⟩, hlf.add hlg⟩

/-- `C_s(G)` as an additive submonoid of `ℕ`. -/
def clopenSideMonoid (s : Bool) : AddSubmonoid ℕ where
  carrier := G.clopenSide s
  zero_mem' := by
    rw [G.mem_clopenSide_iff_load]
    exact ⟨0, ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp, by simp⟩, .const 0⟩
  add_mem' := by
    intro a b ha hb
    rw [G.mem_clopenSide_iff_load] at ha hb ⊢
    obtain ⟨f, hf, hlf⟩ := ha
    obtain ⟨g, hg, hlg⟩ := hb
    exact ⟨f + g, ⟨⟨fun x i h => by simp [hf.off x i h, hg.off x i h],
      fun x i h => by simp [hf.symm x i h, hg.symm x i h]⟩,
      fun x hx => by simpa [Finset.sum_add_distrib] using add_le_add (hf.source x hx) (hg.source x hx),
      fun x hx => by simpa [Finset.sum_add_distrib] using add_le_add (hf.target x hx) (hg.target x hx)⟩,
      hlf.add hlg⟩

/-- `B(G)` as an additive submonoid of `ℕ`. -/
def borelPerfectMonoid [MeasurableSpace V] [BorelSpace V] : AddSubmonoid ℕ where
  carrier := G.borelPerfect
  zero_mem' := by
    rw [G.mem_borelPerfect_iff_load]
    exact ⟨0, ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp⟩, .of_lc (.const 0)⟩
  add_mem' := by
    intro a b ha hb
    rw [G.mem_borelPerfect_iff_load] at ha hb ⊢
    obtain ⟨f, hf, hbf⟩ := ha
    obtain ⟨g, hg, hbg⟩ := hb
    exact ⟨f + g, ⟨⟨fun x i h => by simp [hf.off x i h, hg.off x i h],
      fun x i h => by simp [hf.symm x i h, hg.symm x i h]⟩,
      fun x => by simp [Finset.sum_add_distrib, hf.total, hg.total]⟩, add_isBorelMap hbf hbg⟩

/-- `B_s(G)` as an additive submonoid of `ℕ`. -/
def borelSideMonoid [MeasurableSpace V] [BorelSpace V] (s : Bool) : AddSubmonoid ℕ where
  carrier := G.borelSide s
  zero_mem' := by
    rw [G.mem_borelSide_iff_load]
    exact ⟨0, ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp, by simp⟩, .of_lc (.const 0)⟩
  add_mem' := by
    intro a b ha hb
    rw [G.mem_borelSide_iff_load] at ha hb ⊢
    obtain ⟨f, hf, hbf⟩ := ha
    obtain ⟨g, hg, hbg⟩ := hb
    exact ⟨f + g, ⟨⟨fun x i h => by simp [hf.off x i h, hg.off x i h],
      fun x i h => by simp [hf.symm x i h, hg.symm x i h]⟩,
      fun x hx => by simpa [Finset.sum_add_distrib] using add_le_add (hf.source x hx) (hg.source x hx),
      fun x hx => by simpa [Finset.sum_add_distrib] using add_le_add (hf.target x hx) (hg.target x hx)⟩,
      add_isBorelMap hbf hbg⟩

theorem degree_mem_clopenPerfect {d : ℕ} (hd : G.Regular d) : d ∈ G.clopenPerfect := by
  rw [G.mem_clopenPerfect_iff_load]
  exact ⟨G.unitLoad, ⟨G.validLoad_unitLoad, G.sum_unitLoad_eq hd⟩, G.locallyConstant_unitLoad⟩

end ColorGraph
end Paper3
