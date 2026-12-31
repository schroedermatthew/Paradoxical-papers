import Paper3.FiniteObs
import Paper3.PartialPhaseLoads
import Paper3.PartialLevelBounds

/-!
# Paper 3, §5 (Lemma 6): Source-level exclusion on the four partial forests
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace PartialForests
open TreeSpec BlockTreeSpec TableAlgebra

/-- Unified §5 core: from a Lemma A.3 table `val` on `(partialBlockSpec ... (!s)).cyclicTreeSpec N`
with `Nat.Coprime d (2 * N + 1)` and `k < (d - 1)^(2 * m - 1)`, deduce `k ∈ D_s`! -/
theorem lemma6_from_table {d m N k p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hcop : Nat.Coprime d (2 * N + 1))
    {D0 D1 : AddSubmonoid ℕ} (s : Bool)
    (hd0 : d ∈ D0) (hd1 : d ∈ D1)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (ha0 : ∀ r, a0 r ∈ D0) (ha1 : ∀ r, a1 r ∈ D1)
    (hg0 : ∀ r, g r ∈ D0) (hg1 : ∀ r, g r ∈ D1)
    (hcomp0 : ∀ x ∈ D0, (d - 1) * x ∈ D1) (hcomp1 : ∀ x ∈ D1, (d - 1) * x ∈ D0)
    (hk_lt : k < (d - 1) ^ (2 * m - 1))
    (val : EdgeKind ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N) s → ℕ)
    (hval_lo : ∀ st (hst : st ∈ ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).allowedStar)
      (hside : levelSide (!s) st.1 = s),
      k ≤ ∑ idx : StarIdx ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N) st,
        val ⟨idx.1, st.1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).2,
          hside,
          by
            have hbip := ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).star_bipartite
              st hst idx.1 _ _ (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd_spec st idx)
            change levelSide (!s) _ = !levelSide (!s) st.1 at hbip
            rw [hside] at hbip; exact hbip,
          ⟨st, hst, rfl, ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd_spec st idx⟩⟩)
    (hval_hi : ∀ st (hst : st ∈ ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).allowedStar)
      (hside : levelSide (!s) st.1 = !s),
      (∑ idx : StarIdx ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N) st,
        val ⟨idx.1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).1,
          st.1,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd st idx).2,
          by
            have hbip := ((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).star_bipartite
              st hst idx.1 _ _ (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).starEnd_spec st idx)
            change levelSide (!s) _ = !levelSide (!s) st.1 at hbip
            rw [hside, Bool.not_not] at hbip; exact hbip,
          hside,
          (((partialBlockSpec d hd m hm a0 a1 g (!s)).cyclicTreeSpec N).extHR st hst idx).hex⟩) ≤ k) :
    k ∈ (if s = false then D0 else D1) := by
  have : NeZero (2 * N + 1) := ⟨by omega⟩
  obtain ⟨xval, yval, hP0_le, hAj_ge, hPj1_le⟩ := lemma6_level_bounds hd hm s val hval_lo hval_hi
  -- Helper: summing `∑_{r ≠ a} u r` over `a : Fin d` gives `(d - 1) * ∑ r, u r`!
  have hsum_erase : ∀ u : Fin d → ℕ,
      (∑ a : Fin d, ∑ r ∈ Finset.univ.erase a, u r) = (d - 1) * ∑ r : Fin d, u r := by
    intro u
    have h1 : ∀ a : Fin d, (∑ r ∈ Finset.univ.erase a, u r) + u a = ∑ r : Fin d, u r :=
      fun a => Finset.sum_erase_add _ _ (Finset.mem_univ a)
    have h2 : (∑ a : Fin d, ∑ r ∈ Finset.univ.erase a, u r) + ∑ a : Fin d, u a =
        d * ∑ r : Fin d, u r := by
      calc (∑ a : Fin d, ∑ r ∈ Finset.univ.erase a, u r) + ∑ a : Fin d, u a
          = ∑ a : Fin d, ((∑ r ∈ Finset.univ.erase a, u r) + u a) := (Finset.sum_add_distrib).symm
        _ = ∑ _a : Fin d, ∑ r : Fin d, u r := Finset.sum_congr rfl fun a _ => h1 a
        _ = d * ∑ r : Fin d, u r := by simp
    have h3 : (d - 1) * (∑ r : Fin d, u r) + ∑ r : Fin d, u r = d * ∑ r : Fin d, u r := by
      rw [Nat.sub_mul, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))
    omega
  -- §5.1: On EVERY full list `(C, V, t, π)`, `X 0 = Y 0 = k` and `xval 0 = yval 0`!
  have hm0 : 0 < m := by omega
  have hfull_eq : ∀ {C : Fin d → Fin (d + 1)} (_hC : Function.Injective C)
      {V : Fin d → ThreeBox a0 a1 g} (hfull : (∑ r : Fin d, visBoxVal (V r)) = ThreeTotal a0 a1 g)
      (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      (∑ r : Fin d, xval ⟨0, hm⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1)))) = k ∧
      ∀ r : Fin d, xval ⟨0, hm⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) =
        yval ⟨0, hm⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) := by
    intro C hC V hfull t π
    let X (j : ℕ) : ℕ :=
      if hj : j < m then ∑ r : Fin d, xval ⟨j, hj⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) else 0
    let Y (j : ℕ) : ℕ :=
      if hj : j < m then ∑ r : Fin d, yval ⟨j, hj⟩ (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) else 0
    have hX0 : X 0 ≤ k := by
      simp only [X, hm0, ↓reduceDIte]
      exact hP0_le hC (visAdmissible_of_full hfull (!s)) t π
    have hXm : X m = 0 := by simp [X]
    have hlo_j : ∀ j < m, (d - 1) * X j + Y j ≥ d * k := by
      intro j hj
      have hsum_a := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin d) _ =>
        hAj_ge ⟨j, hj⟩ hC (visAdmissible_of_full hfull s) a t π
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.sum_add_distrib, hsum_erase] at hsum_a
      simpa [X, Y, hj] using hsum_a
    have hhi_j : ∀ j < m, (d - 1) * Y j + X (j + 1) ≤ d * k := by
      intro j hj
      have hsum_a := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin d) _ =>
        hPj1_le ⟨j, hj⟩ hC hfull a t π
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.sum_add_distrib, hsum_erase] at hsum_a
      by_cases hj1 : j + 1 < m
      · simp only [hj1, ↓reduceDIte] at hsum_a
        simpa [X, Y, hj, hj1] using hsum_a
      · simp only [hj1, ↓reduceDIte, Finset.sum_const_zero] at hsum_a
        simpa [X, Y, hj, hj1] using hsum_a
    obtain ⟨hX0_eq, hY0_eq⟩ := level_sums_force_eq hd hm hk_lt X Y hX0 hXm hlo_j hhi_j
    simp only [X, Y, hm0, ↓reduceDIte] at hX0_eq hY0_eq
    refine ⟨hX0_eq, entrywise_eq_of_sums _ _ hX0_eq hY0_eq fun a =>
      hAj_ge ⟨0, hm⟩ hC (visAdmissible_of_full hfull s) a t π⟩
  -- Entrywise equality `xval 0 = yval 0` everywhere!
  have hxy0 : ∀ c v t, xval ⟨0, hm⟩ c v t = yval ⟨0, hm⟩ c v t := by
    intro c v t
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C := placeFirst (by omega : 1 ≤ d) c rest
    have hC := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    have h := (hfull_eq hC (sum_pairFullVec hd v) t (Equiv.refl _)).2 ⟨0, by omega⟩
    simpa [C, placeFirst, pairFullVec] using h
  -- §5.2: Eliminate edge color `c` and cyclic mark `t`!
  let w := ThreeTotal a0 a1 g
  let gfun (c : Fin (d + 1)) (v : ThreeIdx p0 p1 pg → ℕ) (t : ZMod (2 * N + 1)) : ℕ :=
    if hv : v ≤ w then xval ⟨0, hm⟩ c (mkVisBox v hv) t else 0
  have hgfun_full : ∀ (C : Fin d → Fin (d + 1)) (V : Fin d → ThreeIdx p0 p1 pg → ℕ)
      (t : ZMod (2 * N + 1)) (π : Equiv.Perm (Fin d)),
      Function.Injective C → (∑ r : Fin d, V r) = w →
      ∑ r : Fin d, gfun (C r) (V r) (t + ((π r).1 : ZMod (2 * N + 1))) = k := by
    intro C V t π hC hV
    have hVle : ∀ r : Fin d, V r ≤ w := fun r b => by
      have h1 : V r b ≤ ∑ u : Fin d, V u b :=
        Finset.single_le_sum (f := fun u : Fin d => V u b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h2 := congrFun hV b
      rw [Finset.sum_apply] at h2
      exact h1.trans h2.le
    let Vb : Fin d → ThreeBox a0 a1 g := fun r => mkVisBox (V r) (hVle r)
    have hfull_b : (∑ r : Fin d, visBoxVal (Vb r)) = w := by simpa [Vb] using hV
    have hEq := (hfull_eq hC hfull_b t π).1
    refine (Finset.sum_congr rfl fun r _ => by simp [gfun, hVle r, Vb]).trans hEq
  have helim := elim_color_and_cycle hd hcop w gfun hgfun_full
  let f (v : ThreeIdx p0 p1 pg → ℕ) : ℕ := gfun ⟨0, by omega⟩ v 0
  have hf_eq : ∀ c v t, xval ⟨0, hm⟩ c v t = f (visBoxVal v) := fun c v t => by
    have hle : visBoxVal v ≤ w := visBoxVal_le v
    have h := helim c ⟨0, by omega⟩ (visBoxVal v) hle t 0
    have hmk : mkVisBox (visBoxVal v) hle = v := visBox_ext rfl
    simpa [f, gfun, hle, hmk] using h
  -- §5.3: Apply `mem_side_monoid_of_box`!
  let C0 : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
  have hC0 : Function.Injective C0 := fun x y h => Fin.ext (by simpa [C0] using Fin.ext_iff.mp h)
  have hV_le_of_adm : ∀ {sb : Bool} {V : Fin d → ThreeIdx p0 p1 pg → ℕ},
      VisAdmissible a0 a1 g sb V → ∀ r : Fin d, V r ≤ w := by
    intro sb V hadm r b
    have h1 : V r b ≤ ∑ u : Fin d, V u b :=
      Finset.single_le_sum (f := fun u : Fin d => V u b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    refine h1.trans ?_
    rcases b with i0 | i1 | ig
    · cases sb with
      | false => simpa [w, ThreeTotal, visTotal] using (hadm.2.1 i0).le
      | true => simpa [w, ThreeTotal, visTotal] using hadm.2.1 i0
    · cases sb with
      | false => simpa [w, ThreeTotal, visTotal] using hadm.2.2 i1
      | true => simpa [w, ThreeTotal, visTotal] using (hadm.2.2 i1).le
    · simpa [w, ThreeTotal, visTotal] using (hadm.1 ig).le
  refine mem_side_monoid_of_box hd s hd0 hd1 ha0 ha1 hg0 hg1 hcomp0 hcomp1 f ?_ ?_
  · intro V hV
    have h := hgfun_full C0 V 0 (Equiv.refl _) hC0 hV
    have hVle : ∀ r, V r ≤ w := fun r b => by
      have h1 : V r b ≤ ∑ u : Fin d, V u b :=
        Finset.single_le_sum (f := fun u : Fin d => V u b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h2 := congrFun hV b
      rw [Finset.sum_apply] at h2
      exact h1.trans h2.le
    refine (Finset.sum_congr rfl fun r _ => (helim (C0 r) ⟨0, by omega⟩ (V r) (hVle r) _ 0).symm).trans h
  · intro V hadm
    have hVle := hV_le_of_adm hadm
    let Vb : Fin d → ThreeBox a0 a1 g := fun r => mkVisBox (V r) (hVle r)
    have hadm_b : VisAdmissible a0 a1 g s (fun r => visBoxVal (Vb r)) := hadm
    have hA := hAj_ge ⟨0, hm⟩ hC0 hadm_b ⟨0, by omega⟩ 0 (Equiv.refl _)
    simp only [Equiv.refl_apply] at hA
    have hsum : (∑ r ∈ Finset.univ.erase ⟨0, by omega⟩,
          xval ⟨0, hm⟩ (C0 r) (Vb r) (0 + (r.1 : ZMod (2 * N + 1)))) +
        yval ⟨0, hm⟩ (C0 ⟨0, by omega⟩) (Vb ⟨0, by omega⟩) (0 + ((⟨0, by omega⟩ : Fin d).1 : ZMod (2 * N + 1))) =
        ∑ r : Fin d, f (V r) := by
      rw [← hxy0, ← Finset.sum_erase_add Finset.univ (fun r : Fin d => f (V r)) (Finset.mem_univ ⟨0, by omega⟩)]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by rw [hf_eq]; rfl
      · rw [hf_eq]; rfl
    rwa [hsum] at hA

/-- **Lemma 6 (`T`-space, §5)**: on the `T`-space with `A`-levels on side `s`, any Borel valid
load in `{0, ..., k}` covering all `A`-levels (sum `≥ k`) with sum `≤ k` at all `P`-levels
forces `k ∈ T_s` (assuming `m` is large enough for `T_s`). -/
theorem lemma6_source_test_T {d m k p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {T0 T1 : AddSubmonoid ℕ} (s : Bool)
    (hd0 : d ∈ T0) (hd1 : d ∈ T1)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (ha0 : ∀ r, a0 r ∈ T0) (ha1 : ∀ r, a1 r ∈ T1)
    (hg0 : ∀ r, g r ∈ T0) (hg1 : ∀ r, g r ∈ T1)
    (hcomp0 : ∀ x ∈ T0, (d - 1) * x ∈ T1) (hcomp1 : ∀ x ∈ T1, (d - 1) * x ∈ T0)
    (hdepth : ∀ n, n ∉ (if s = false then T0 else T1) → n < (d - 1) ^ (2 * m - 1))
    [MeasurableSpace (FullTree (partialBlockSpec d hd m hm a0 a1 g (!s)).visTreeSpec)]
    [BorelSpace (FullTree (partialBlockSpec d hd m hm a0 a1 g (!s)).visTreeSpec)]
    (ℓ : FullTree (partialBlockSpec d hd m hm a0 a1 g (!s)).visTreeSpec → Fin (d + 1) → ℕ)
    (hvalid : (partialBlockSpec d hd m hm a0 a1 g (!s)).visTreeSpec.toColorGraph.ValidLoad ℓ)
    (hborel : IsBorelMap ℓ)
    (hle_k : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x, levelSide (!s) (x.1.1 RWord.nil).2.1 = s → k ≤ ∑ c : Fin (d + 1), ℓ x c)
    (hhi : ∀ x, levelSide (!s) (x.1.1 RWord.nil).2.1 = !s → ∑ c : Fin (d + 1), ℓ x c ≤ k) :
    k ∈ (if s = false then T0 else T1) := by
  by_contra hnot
  have hk_lt : k < (d - 1) ^ (2 * m - 1) := hdepth k hnot
  let bspec := partialBlockSpec d hd m hm a0 a1 g (!s)
  let cspec := bspec.cyclicTreeSpec 0
  let : MeasurableSpace (FullTree cspec) := borel (FullTree cspec)
  have : BorelSpace (FullTree cspec) := ⟨rfl⟩
  let ℓ0 : FullTree cspec → Fin (d + 1) → ℕ := fun x => ℓ (bspec.forgetZMod1 x)
  have hvalid0 : cspec.toColorGraph.ValidLoad ℓ0 :=
    ⟨fun x c hnot' => hvalid.off (bspec.forgetZMod1 x) c hnot',
     fun x c hact => by
       change ℓ (bspec.forgetZMod1 (cspec.fullTurn c x)) c = ℓ (bspec.forgetZMod1 x) c
       rw [bspec.forgetZMod1_turn c x]
       exact hvalid.symm (bspec.forgetZMod1 x) c hact⟩
  have hborel0 : IsBorelMap ℓ0 := fun v =>
    (hborel v).preimage (bspec.continuous_forgetZMod1.measurable)
  obtain ⟨val, _, hval_lo, hval_hi⟩ :=
    lemmaA3_edge_games cspec s k (fun _ => k) (fun _ => k) ℓ0 hvalid0 hborel0
      (fun x c => hle_k _ c) (fun x hx => hlo _ hx) (fun x hx => hhi _ hx)
  exact hnot (lemma6_from_table hd hm (Nat.coprime_one_right d) s hd0 hd1
    ha0 ha1 hg0 hg1 hcomp0 hcomp1 hk_lt val hval_lo hval_hi)

/-- **Lemma 6 (`U`-space, §5)**: on the `U`-space with `A`-levels on side `s`, any locally
constant valid load in `{0, ..., k}` covering all `A`-levels (sum `≥ k`) with sum `≤ k` at all
`P`-levels forces `k ∈ U_s` (assuming `m` is large enough for `U_s`). -/
theorem lemma6_source_test_U {d m k p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {U0 U1 : AddSubmonoid ℕ} (s : Bool)
    (hd0 : d ∈ U0) (hd1 : d ∈ U1)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (ha0 : ∀ r, a0 r ∈ U0) (ha1 : ∀ r, a1 r ∈ U1)
    (hg0 : ∀ r, g r ∈ U0) (hg1 : ∀ r, g r ∈ U1)
    (hcomp0 : ∀ x ∈ U0, (d - 1) * x ∈ U1) (hcomp1 : ∀ x ∈ U1, (d - 1) * x ∈ U0)
    (hdepth : ∀ n, n ∉ (if s = false then U0 else U1) → n < (d - 1) ^ (2 * m - 1))
    (ℓ : FullTree (partialBlockSpec d hd m hm a0 a1 g (!s)).kTreeSpec → Fin (d + 1) → ℕ)
    (hvalid : (partialBlockSpec d hd m hm a0 a1 g (!s)).kTreeSpec.toColorGraph.ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ)
    (hle_k : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x, levelSide (!s) (x.1.1 RWord.nil).2.1 = s → k ≤ ∑ c : Fin (d + 1), ℓ x c)
    (hhi : ∀ x, levelSide (!s) (x.1.1 RWord.nil).2.1 = !s → ∑ c : Fin (d + 1), ℓ x c ≤ k) :
    k ∈ (if s = false then U0 else U1) := by
  by_contra hnot
  have hk_lt : k < (d - 1) ^ (2 * m - 1) := hdepth k hnot
  let bspec := partialBlockSpec d hd m hm a0 a1 g (!s)
  obtain ⟨N, _, hNdvd, ℓc, hvalid_c, hlc_c, hle_c, hlo_c, hhi_c⟩ :=
    bspec.lemma5_finite_observations s k (fun _ => k) (fun _ => k) ℓ hvalid hlc hle_k hlo hhi
  let cspec := bspec.cyclicTreeSpec N
  let : MeasurableSpace (FullTree cspec) := borel (FullTree cspec)
  have : BorelSpace (FullTree cspec) := ⟨rfl⟩
  obtain ⟨val, _, hval_lo, hval_hi⟩ :=
    lemmaA3_edge_games cspec s k (fun _ => k) (fun _ => k) ℓc hvalid_c
      (IsBorelMap.of_lc hlc_c) hle_c hlo_c hhi_c
  have hcop : Nat.Coprime d (2 * N + 1) := by
    obtain ⟨q, rfl⟩ := hNdvd
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1' : Nat.gcd d (2 * (d * q) + 1) ∣ d := Nat.gcd_dvd_left _ _
    have hd2' : Nat.gcd d (2 * (d * q) + 1) ∣ 2 * (d * q) + 1 := Nat.gcd_dvd_right _ _
    have hd3' : Nat.gcd d (2 * (d * q) + 1) ∣ 2 * (d * q) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1' q) 2
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd3').mp hd2')
  exact hnot (lemma6_from_table hd hm hcop s hd0 hd1
    ha0 ha1 hg0 hg1 hcomp0 hcomp1 hk_lt val hval_lo hval_hi)

end PartialForests
end Paper3
