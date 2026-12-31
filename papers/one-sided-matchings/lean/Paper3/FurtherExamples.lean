import Paper3.Examples
import Paper3.IntroFacts

/-!
# Paper 3, §§1.2 & 10: Further consequences for concrete examples

Formalizes:
- `three_colors`: a 3-regular 3-colored graph always has a 1-copy clopen perfect matching in each color (§1.2).
- `figure_one_rows`: all six spectra of the Figure 1 cubic forest (§1.2).
- `expansion_does_not_suffice`: that forest expands, but has no clopen matching on one copy (§1.3).
- `figure_one_open_not_closed`: the set `D` of §2.2 for clopen instructions on four copies.
- Figure 1 with the short generator lists in both directions (§§4–5).
- `first_nonmultiple`: `(d - 1)^(2m)` is the least nonmultiple in the unmodified residue table (§10.1).
- `cubic_four_fails` and `cubic_seven_eight`: cubic spectra when 4 copies fail, using Corollary 10 (§10.2).
- `six_residue_pairs`: exact first residue-1 and residue-2 counts for the §10.3 example.
- `cubic_signed_weights_iff`: `C(G) ≠ 3ℕ₀` iff locally constant signed edge weights of sum 1 exist (§10.1).
-/

namespace Paper3.Examples

/-- In degree three, three colors force a clopen perfect matching on one copy. -/
theorem three_colors {V : Type} [TopologicalSpace V] (G : ColorGraph V (Fin 3))
    (hr : G.Regular 3) : 1 ∈ G.clopenPerfect := by
  classical
  have anyColor (i : Fin 3) : G.IsPerfect 1 (fun _ r => some (i, r)) ∧
      IsLocallyConstant (fun (_ : V) (r : Fin 1) => some (i, r)) := by
    refine ⟨⟨?_, fun _ _ => rfl⟩, IsLocallyConstant.const _⟩
    intro x r j s he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    have hall : (Finset.univ.filter (fun c => x ∈ G.active c)).card =
        (Finset.univ : Finset (Fin 3)).card := by
      simpa using hr x
    exact ⟨Finset.card_filter_eq_iff.mp hall _ (Finset.mem_univ _), rfl⟩
  exact ⟨fun _ r => some (0, r), anyColor 0⟩

/-- The same forest works for every row of Figure 1 and for all larger counts. -/
theorem figure_one_rows :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.clopenPerfect = {n | 3 ∣ n} ∧
      G.clopenSide false = {n | n = 0 ∨ 3 ≤ n} ∧
      G.clopenSide true = {n | n = 0 ∨ 2 ≤ n} ∧
      G.borelSide false = Set.univ ∧ G.borelSide true = Set.univ ∧
      G.borelPerfect = Set.univ ∧ G.bairePerfect = Set.univ := by
  obtain ⟨V,t,m,b,G,hc,hf,hr,hm,hn,p,u,v,w,z,h,_,_,h'⟩ :=
    Theorem1.theorem1_sufficient (d := 3) le_rfl fig1_admissible
  exact ⟨V,t,m,b,G,hc,hf,hr,hm,hn,p,u,v,w,z,by simpa using h,by simpa using h'⟩

/-- §1.3. A finite clopen presentation and expansion do not suffice. On the forest of Figure 1 every
nonempty finite set `F` in one side has at least `2|F| + 1` neighbors, but no clopen matching covers
either side on one copy. -/
theorem expansion_does_not_suffice :
    ∃ (V : Type) (_ : TopologicalSpace V) (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧
      (∀ (s : Bool) (F : Finset V), F.Nonempty → (∀ x ∈ F, G.side x = s) →
        2 * F.card + 1 ≤ (G.finNeighbors F).card) ∧
      1 ∉ G.clopenSide false ∧ 1 ∉ G.clopenSide true := by
  obtain ⟨V, t, _, _, G, hc, hf, hr, _, _, _, u, v, _⟩ := figure_one_rows
  refine ⟨V, t, G, hc, hf, hr, fun s F hF hs => G.forest_expansion hf hr (by decide) hF hs, ?_, ?_⟩
  · rw [u]; norm_num
  · rw [v]; norm_num

/-- §2.2. For clopen instructions the set `D` need only be open. On the forest of Figure 1 clopen
instructions cover either side on four copies. For any two of them `D` is open, but it is not closed,
since no clopen matching on four copies is perfect. -/
theorem figure_one_open_not_closed :
    ∃ (V : Type) (_ : TopologicalSpace V) (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧
      (∃ f g : ColorGraph.Inst V (Fin 4) 4, G.CoversSide false 4 f ∧ G.CoversSide true 4 g ∧
        IsLocallyConstant f ∧ IsLocallyConstant g) ∧
      ∀ f g : ColorGraph.Inst V (Fin 4) 4, G.CoversSide false 4 f → G.CoversSide true 4 g →
        IsLocallyConstant f → IsLocallyConstant g →
        (∀ r, IsOpen (G.cbSet f g r)) ∧ ∃ r, ¬ IsClosed (G.cbSet f g r) := by
  obtain ⟨V, t, _, _, G, hc, hF, hr, hm, _, p, u, v, _⟩ := figure_one_rows
  obtain ⟨f, hf, hfc⟩ : 4 ∈ G.clopenSide false := by rw [u]; norm_num
  obtain ⟨g, hg, hgc⟩ : 4 ∈ G.clopenSide true := by rw [v]; norm_num
  refine ⟨V, t, G, hc, hF, hr, hm, ⟨f, g, hf, hg, hfc, hgc⟩, fun f g hf hg hfc hgc =>
    ⟨G.isOpen_cbSet hfc hgc, ?_⟩⟩
  by_contra! h
  have h4 : 4 ∈ G.clopenPerfect :=
    ⟨G.cbInst f g, G.isPerfect_cbInst hf hg, G.isLocallyConstant_cbInst hfc hgc h⟩
  rw [p] at h4
  norm_num at h4

/-- The first count found in the unmodified table is itself a nonmultiple. -/
theorem first_nonmultiple {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) :
    IsLeast {k : ℕ | k ∈ residueTable hd hm false ∧ ¬ d ∣ k} ((d - 1) ^ (2 * m)) := by
  obtain ⟨hmem, hsmall, _, _⟩ := residueTable_unmodified_props hd hm
  refine ⟨⟨hmem, ?_⟩, ?_⟩
  · rw [← d_mul_tableL_add_one (m := m) hd]
    intro hdvd
    have one : d ∣ 1 := by
      simpa using Nat.dvd_sub hdvd (dvd_mul_right d (tableL d m))
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega
  · rintro k ⟨hk, hnd⟩
    exact le_of_not_gt (fun h => hnd (hsmall k hk h))

/-- If four fails, no count in residue one can occur before seven. -/
theorem cubic_four_fails {S : AddSubmonoid ℕ} (h3 : 3 ∈ S) (h4 : 4 ∉ S)
    {k : ℕ} (hk : k ∈ S) (hr : k % 3 = 1) : 7 ≤ k := by
  have h1 : 1 ∉ S := fun h => h4 (S.add_mem h h3)
  have hk1 : k ≠ 1 := fun e => h1 (e ▸ hk)
  have hk4 : k ≠ 4 := fun e => h4 (e ▸ hk)
  omega

/-- The example (7,8) realizes precisely 0, 3, 6 and all counts from 7 on. -/
theorem cubic_seven_eight :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : MeasurableSpace V) (_ : BorelSpace V)
      (G : ColorGraph V (Fin 4)),
      IsCantor V ∧ G.IsForest ∧ G.Regular 3 ∧ G.Minimal ∧ ¬ G.HasInvariantProb ∧
      G.borelPerfect = {n | n = 0 ∨ n = 3 ∨ n = 6 ∨ 7 ≤ n} ∧
      IsFirstMod3 G.borelPerfect 1 7 ∧ IsFirstMod3 G.borelPerfect 2 8 := by
  obtain ⟨V, t, m, b, G, hc, hf, hr, hm, hn, hB, ha, hb⟩ :=
    corollary10_sufficient (a := 7) (b := 8) (by decide) (by decide) (by decide) (by decide)
  refine ⟨V, t, m, b, G, hc, hf, hr, hm, hn, ?_, ha, hb⟩
  rw [hB]; ext k
  change (3 ∣ k ∨ (k % 3 = 1 ∧ 7 ≤ k) ∨ (k % 3 = 2 ∧ 8 ≤ k)) ↔ k = 0 ∨ k = 3 ∨ k = 6 ∨ 7 ≤ k
  omega

/-- Each pair gives the first counts in residues one and two of §10.3. -/
theorem six_residue_pairs :
    let first := fun (S : Set ℕ) a b => IsFirstMod3 S 1 a ∧ IsFirstMod3 S 2 b
    first (gen3 4) 4 8 ∧ first (gen3 5) 10 5 ∧
    first (gen3 7) 7 14 ∧ first (gen3 8) 16 8 ∧
    first ((gen3 4 : Set ℕ) ∩ (gen3 5 : Set ℕ)) 10 8 := by
  refine ⟨⟨⟨⟨0,1,rfl⟩,by decide,by decide,?_⟩,⟨⟨0,2,rfl⟩,by decide,by decide,?_⟩⟩,
    ⟨⟨⟨0,2,rfl⟩,by decide,by decide,?_⟩,⟨⟨0,1,rfl⟩,by decide,by decide,?_⟩⟩,
    ⟨⟨⟨0,1,rfl⟩,by decide,by decide,?_⟩,⟨⟨0,2,rfl⟩,by decide,by decide,?_⟩⟩,
    ⟨⟨⟨0,2,rfl⟩,by decide,by decide,?_⟩,⟨⟨0,1,rfl⟩,by decide,by decide,?_⟩⟩,
    ⟨⟨⟨2,1,rfl⟩,⟨0,2,rfl⟩⟩,by decide,by decide,?_⟩,
    ⟨⟨⟨0,2,rfl⟩,⟨1,1,rfl⟩⟩,by decide,by decide,?_⟩⟩
  all_goals
    rintro k hk _ hr
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_gen3] at hk
    obtain ⟨x,y,h⟩ := hk
    omega

/-- A count in residue two doubles to a count in residue one. Subtracting
a constant load then gives signed weights of sum one. Conversely, any such
weights become a perfect nonnegative load after a uniform shift. -/
theorem cubic_signed_weights_iff {V I : Type} [TopologicalSpace V] [CompactSpace V]
    [Fintype I] (G : ColorGraph V I) (hr : G.Regular 3) :
    G.clopenPerfect ≠ {n | 3 ∣ n} ↔
      ∃ w : V → I → ℤ, G.ValidLoad w ∧ IsLocallyConstant w ∧ ∀ x, ∑ i, w x i = 1 := by
  classical
  constructor
  · intro hne
    have hex : ∃ n ∈ G.clopenPerfect, ¬3 ∣ n := by
      by_contra! h
      apply hne
      ext n
      change n ∈ G.clopenPerfect ↔ 3 ∣ n
      refine ⟨h n, ?_⟩
      rintro ⟨q,rfl⟩
      have h3 : 3 ∈ G.clopenPerfectMonoid := G.degree_mem_clopenPerfect hr
      change 3 * q ∈ G.clopenPerfectMonoid
      simpa [smul_eq_mul, mul_comm] using G.clopenPerfectMonoid.nsmul_mem h3 q
    obtain ⟨n,hn,hnd⟩ := hex
    obtain ⟨k,hk,he⟩ : ∃ k ∈ G.clopenPerfect, k % 3 = 1 := by
      by_cases h : n % 3 = 1
      · exact ⟨n,hn,h⟩
      · exact ⟨n+n,G.clopenPerfectMonoid.add_mem hn hn,by omega⟩
    obtain ⟨L,hL,hc⟩ := (G.mem_clopenPerfect_iff_load k).mp hk
    let q : ℤ := (k / 3 : ℕ)
    refine ⟨fun x i => (L x i : ℤ) - q * G.unitLoad x i, ⟨?_,?_⟩,
      (hc.prodMk G.locallyConstant_unitLoad).comp (fun p i => (p.1 i : ℤ) - q * p.2 i), ?_⟩
    · intro x i hi
      rw [hL.off x i hi, G.validLoad_unitLoad.off x i hi]
      simp
    · intro x i hi
      rw [hL.symm x i hi, G.validLoad_unitLoad.symm x i hi]
    · intro x
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
        hL.total x, G.sum_unitLoad_eq hr x]
      dsimp [q]
      omega
  · rintro ⟨w, hw, hc, hs⟩ heq
    let S := hc.range_finite.toFinset
    let N := S.sup fun u => Finset.univ.sup (fun i => (u i).natAbs)
    have bound (x : V) (i : I) : (w x i).natAbs ≤ N := by
      have hx : w x ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩
      exact (Finset.le_sup (f := fun j => (w x j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun u : I → ℤ => Finset.univ.sup (fun j => (u j).natAbs)) hx)
    let L : V → I → ℕ := fun x i => (w x i + (N : ℤ) * G.unitLoad x i).toNat
    have shift (x : V) (i : I) :
        (L x i : ℤ) = w x i + (N : ℤ) * G.unitLoad x i := by
      apply Int.toNat_of_nonneg
      by_cases h : x ∈ G.active i
      · have hu : G.unitLoad x i = 1 := by simp [ColorGraph.unitLoad, h]
        rw [hu, Nat.cast_one, mul_one]
        have := bound x i
        omega
      · simp [hw.off x i h, G.validLoad_unitLoad.off x i h]
    have hk : 1 + N * 3 ∈ G.clopenPerfect := by
      apply (G.mem_clopenPerfect_iff_load _).mpr
      refine ⟨L, ⟨⟨?_,?_⟩,?_⟩, (hc.prodMk G.locallyConstant_unitLoad).comp
        (fun p i => (p.1 i + (N : ℤ) * p.2 i).toNat)⟩
      · intro x i hi
        simp only [L, hw.off x i hi, G.validLoad_unitLoad.off x i hi]
        simp
      · intro x i hi
        simp only [L, hw.symm x i hi, G.validLoad_unitLoad.symm x i hi]
      · intro x
        apply Int.ofNat_inj.mp
        rw [Nat.cast_sum]
        simp only [shift, Finset.sum_add_distrib, hs x, ← Finset.mul_sum, ← Nat.cast_sum,
          G.sum_unitLoad_eq hr x, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    rw [heq] at hk
    change 3 ∣ 1 + N * 3 at hk
    omega

/-! ### Illustrative concrete computations from §§2.1, 3.1, 3.4, 4.1, 5.1, and 6.1 -/

/-- **§2.1 (complement-load numerical illustration)**: For `c = 3`, a source with loads `(2, 1, 0)`
gives capacities `(1, 2, 3)` summing to `6`; a former target with loads `(0, 1, 1)` offers
`(3, 2, 2)`, which trims to `(3, 2, 1)` covering `6` copies. -/
theorem example_sec21_complement :
    let capSrc : Fin 3 → ℕ := ![3 - 2, 3 - 1, 3 - 0]
    let offerTar : Fin 3 → ℕ := ![3 - 0, 3 - 1, 3 - 1]
    let keepTar : Fin 3 → ℕ := ![3, 2, 1]
    (capSrc 0 = 1 ∧ capSrc 1 = 2 ∧ capSrc 2 = 3 ∧ ∑ i : Fin 3, capSrc i = 6) ∧
    (offerTar 0 = 3 ∧ offerTar 1 = 2 ∧ offerTar 2 = 2 ∧
      (∀ i, keepTar i ≤ offerTar i) ∧ ∑ i : Fin 3, keepTar i = 6) := by
  decide

/-- §2.1. The trimming rule keeps `3, 2, 1` of the offer `3, 2, 2` for six copies. -/
theorem example_sec21_trim :
    trimSeq 6 (![3 - 0, 3 - 1, 3 - 1] : Fin 3 → ℕ) = ![3, 2, 1] := by
  funext i
  fin_cases i <;> simp [trimSeq, prefixSum, Finset.sum_filter, Fin.sum_univ_three]

/-- **§3.1 (Figure 2 concrete evaluation)**: For `d = 3`, the Borel phase `φ` vanishes at both
`x(-6)` and `x(6)`, while the tail label `λ` takes value `2` at both `x(-1)` and `x(0)`. -/
theorem figure_two_eval :
    KMark.phase (d := 3) (KMark.pt (-6)) = 0 ∧
    KMark.phase (d := 3) (KMark.pt 6) = 0 ∧
    tailLabel 3 (-1) = 2 ∧
    tailLabel 3 0 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext; simp [KMark.phase, zModFin]
  · apply Fin.ext; simp [KMark.phase, zModFin]
  · apply Fin.ext; simp [tailLabel]
  · apply Fin.ext; simp [tailLabel]

/-- §3.1 (Figure 2). The arrow closes the interval from `-6` to `6`. Across this join the phase does
not increase by one, but the tail label does. -/
theorem figure_two_join :
    KMark.phase (d := 3) (KMark.pt (-6)) ≠ KMark.phase (d := 3) (KMark.pt 6) + 1 ∧
    tailLabel 3 (-6) = tailLabel 3 6 + 1 := by
  decide

/-- **§3.4 (13-position Figure 2 cycle orbit)**: Starting at `0` in `ZMod 13`, successive steps
by `3` visit `0, 3, 6, -4, -1, 2, 5, -5, -2, 1, 4, -6, -3`, covering all 13 residues; hence no
`b : ZMod 13 → ℕ` has every length-3 block sum equal to `1`. -/
theorem figure_two_cycle_orbit :
    (List.ofFn (fun i : Fin 13 => ((3 * i.1 : ℕ) : ZMod 13)) =
      [(0 : ZMod 13), 3, 6, -4, -1, 2, 5, -5, -2, 1, 4, -6, -3]) ∧
    ¬ ∃ b : ZMod 13 → ℕ, ∀ t : ZMod 13, b t + b (t + 1) + b (t + 2) = 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨b, hb⟩
  have hstep : ∀ t : ZMod 13, b (t + 3) = b t := fun t => by
    have h1 := hb t
    have h2 := hb (t + 1)
    have h3 : t + 1 + 1 = t + 2 := by ring
    have h4 : t + 1 + 2 = t + 3 := by ring
    rw [h3, h4] at h2
    omega
  have hmul : ∀ n : ℕ, b ((3 * n : ℕ) : ZMod 13) = b 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : ((3 * (n + 1) : ℕ) : ZMod 13) = ((3 * n : ℕ) : ZMod 13) + 3 := by push_cast; ring
      rw [hcast, hstep, ih]
  have h1 : b 1 = b 0 := by rw [show (1 : ZMod 13) = ((3 * 9 : ℕ) : ZMod 13) by decide]; exact hmul 9
  have h2 : b 2 = b 0 := by rw [show (2 : ZMod 13) = ((3 * 5 : ℕ) : ZMod 13) by decide]; exact hmul 5
  have h0 := hb 0
  rw [zero_add, zero_add, h1, h2] at h0
  omega

open PartialForests in
/-- §4.1. The two unpadded source blocks of Figure 1 generate exactly the two
clopen one-sided spectra when the degree is included. -/
theorem figure_one_generators (s : Bool) :
    AddSubmonoid.closure (insert 3 (Set.range
      (sideGenerators (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) s))) =
      (if s = false then threshMonoid 3 else threshMonoid 2) := by
  let a := sideGenerators (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) s
  let D := AddSubmonoid.closure (insert 3 (Set.range a))
  have h3 : 3 ∈ D := AddSubmonoid.subset_closure (Or.inl rfl)
  have ha : ∀ j, a j ∈ D := fun j => AddSubmonoid.subset_closure (Or.inr ⟨j, rfl⟩)
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro x (rfl | ⟨j, rfl⟩)
    · cases s <;> simp
    · cases s <;> fin_cases j <;> simp [sideGenerators]
  · intro k hk
    change k ∈ D
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h : 6 ≤ k
      · have hsub : k - 3 ∈ (if s = false then threshMonoid 3 else threshMonoid 2) := by
          cases s <;> simp <;> omega
        simpa [Nat.sub_add_cancel (by omega : 3 ≤ k)] using
          D.add_mem (ih (k - 3) (by omega) hsub) h3
      cases s
      · simp at hk
        rcases (show k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl
        · exact D.zero_mem
        · exact h3
        · exact ha (0 : Fin 2)
        · exact ha (1 : Fin 2)
      · simp at hk
        have h2 : 2 ∈ D := ha (0 : Fin 1)
        rcases (show k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact D.zero_mem
        · exact h2
        · exact h3
        · exact D.add_mem h2 h2
        · exact D.add_mem h2 h3

open PartialForests TreeSpec in
/-- §4.3. The positive direction for every allowed count with Figure 1's actual
lists, on either side and for either choice of terminal side. -/
theorem example_fig1_positive_generators (m k : ℕ) (hm : 1 ≤ m) (i s : Bool)
    (hk : k ∈ (if s = false then threshMonoid 3 else threshMonoid 2)) :
    let spec := (partialBlockSpec 3 le_rfl m hm
      (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) i).kTreeSpec
    ∃ ℓ : FullTree spec → Fin 4 → ℕ,
      spec.toColorGraph.ValidLoad ℓ ∧ IsLocallyConstant ℓ ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
        ∑ c : Fin 4, ℓ x c = k) ∧
      (∀ x, spec.side (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
        ∀ c, ℓ x c = 0) ∧
      (∀ x, ∑ c : Fin 4, ℓ x c ≤ k) := by
  rw [← figure_one_generators s] at hk
  exact exists_pos_clopen_load_U_of_generators le_rfl hm
    (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) i s hk

/-- **§4.1 (printed Figure 1 cubic generator example)**: Instantiates Lemma 6 (`lemma6_source_test_U`)
directly with the unequal generator lengths `a₀ = (4, 5)` (length 2), `a₁ = (2)` (length 1),
and `g = (3)` (length 1) in degree `d = 3`. -/
theorem example_fig1_partial_generators (m k : ℕ) (hm : 2 ≤ m) (s : Bool)
    (ℓ : TreeSpec.FullTree (PartialForests.partialBlockSpec 3 le_rfl m (by omega)
      (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) (!s)).kTreeSpec → Fin 4 → ℕ)
    (hvalid : (PartialForests.partialBlockSpec 3 le_rfl m (by omega)
      (![4, 5] : Fin 2 → ℕ) (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) (!s)).kTreeSpec.toColorGraph.ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ)
    (hle_k : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x, PartialForests.levelSide (!s) (x.1.1 RWord.nil).2.1 = s → k ≤ ∑ c : Fin 4, ℓ x c)
    (hhi : ∀ x, PartialForests.levelSide (!s) (x.1.1 RWord.nil).2.1 = !s → ∑ c : Fin 4, ℓ x c ≤ k) :
    k ∈ (if s = false then threshMonoid 3 else threshMonoid 2) := by
  have hd0 : (3 : ℕ) ∈ threshMonoid 3 := Or.inr (by omega)
  have hd1 : (3 : ℕ) ∈ threshMonoid 2 := Or.inr (by omega)
  have ha0 : ∀ r : Fin 2, (![4, 5] : Fin 2 → ℕ) r ∈ threshMonoid 3 := fun r => by
    fin_cases r <;> exact Or.inr (by decide)
  have ha1 : ∀ r : Fin 1, (![2] : Fin 1 → ℕ) r ∈ threshMonoid 2 := fun r => by
    fin_cases r; exact Or.inr (by decide)
  have hg0 : ∀ r : Fin 1, (![3] : Fin 1 → ℕ) r ∈ threshMonoid 3 := fun r => by
    fin_cases r; exact hd0
  have hg1 : ∀ r : Fin 1, (![3] : Fin 1 → ℕ) r ∈ threshMonoid 2 := fun r => by
    fin_cases r; exact hd1
  have hcomp0 : ∀ x ∈ threshMonoid 3, 2 * x ∈ threshMonoid 2 := by
    rintro x (rfl | hx); exact Or.inl rfl; exact Or.inr (by omega)
  have hcomp1 : ∀ x ∈ threshMonoid 2, 2 * x ∈ threshMonoid 3 := by
    rintro x (rfl | hx); exact Or.inl rfl; exact Or.inr (by omega)
  have hdepth : ∀ n, n ∉ (if s = false then threshMonoid 3 else threshMonoid 2) → n < 2 ^ (2 * m - 1) := by
    intro n hn
    have hpow : 8 ≤ 2 ^ (2 * m - 1) :=
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    cases s <;> simp [threshMonoid] at hn <;> omega
  exact PartialForests.lemma6_source_test_U (d := 3) (m := m) le_rfl (by omega) s
    hd0 hd1 ha0 ha1 hg0 hg1 hcomp0 hcomp1 hdepth ℓ hvalid hlc hle_k hlo hhi

/-- **§5.1 (`d = 3, m = 2` surplus/deficit illustration)**: With `h = 2`, a surplus `Y₀ ≥ k + 1`
under `2 Y_j + X_{j+1} ≤ 3 k` and `2 X_j + Y_j ≥ 3 k` forces `k - X₁ ≥ 2` and `k - X₂ ≥ 8`. -/
theorem example_sec51_surplus (k X₁ X₂ Y₀ Y₁ : ℕ)
    (hsur : k + 1 ≤ Y₀)
    (hP1 : 2 * Y₀ + X₁ ≤ 3 * k)
    (hA1 : 2 * X₁ + Y₁ ≥ 3 * k)
    (hP2 : 2 * Y₁ + X₂ ≤ 3 * k) :
    2 ≤ k - X₁ ∧ 8 ≤ k - X₂ := by
  omega

/-- **§6.1 (Figure 4 concrete transfer illustration)**: In degree `d = 3`, `m = 2`, in one
coordinate of size `3` (e.g. redundant generator `3` in `a₁` allowed to fall short at `P₁`),
replacing outgoing `2` by `1` at `P₁` pairs with replacing backward `2 → 1` and outgoing `1 → 2`
at `A₁`, and backward `1 → 2` at `P₂` where the final slot is discarded. -/
theorem example_fig4_transfer :
    let a0 : Fin 0 → ℕ := Fin.elim0
    let a1 : Fin 1 → ℕ := ![3]
    let g : Fin 0 → ℕ := Fin.elim0
    let idx : PartialForests.ThreeIdx 0 1 0 := Sum.inr (Sum.inl 0)
    let box (n : ℕ) (hn : n ≤ 3) : PartialForests.ThreeBox a0 a1 g :=
      PartialForests.mkVisBox (fun b => match b with
        | Sum.inl r => Fin.elim0 r
        | Sum.inr (Sum.inl _) => n
        | Sum.inr (Sum.inr r) => Fin.elim0 r) (fun b => by
        rcases b with r | r | r
        · exact Fin.elim0 r
        · fin_cases r; simpa [PartialForests.ThreeTotal, TableAlgebra.visTotal, a1] using hn
        · exact Fin.elim0 r)
    let C : {C : Fin 3 → Fin 4 // Function.Injective C} :=
      ⟨fun r => ⟨r.1, by omega⟩, fun x y h => Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
    let L : Charges.OrdList 3 a0 a1 g Unit :=
      (C, ![box 1 (by omega), box 0 (by omega), box 1 (by omega)], (), Equiv.refl _)
    let Lfix := Charges.fixDeficitList (d := 3) le_rfl L
    let step1 := Charges.transferStepPair (d := 3) le_rfl L 1
    let step2 := Charges.transferStepPair (d := 3) le_rfl L 2
    -- At `P₁`: outgoing slot `rLast = 2` drops from `2` (in `Lfix`) to `1` (in `L`).
    PartialForests.visBoxVal (Lfix.2.1 (Charges.rLast le_rfl)) idx = 2 ∧
    PartialForests.visBoxVal (L.2.1 (Charges.rLast le_rfl)) idx = 1 ∧
    -- At `A₁`: backward slot `0` changes `2 → 1` and outgoing slot `2` changes `1 → 2`.
    PartialForests.visBoxVal (step1.1.2.1 (Charges.rZero le_rfl)) idx = 2 ∧
    PartialForests.visBoxVal (step1.2.2.1 (Charges.rZero le_rfl)) idx = 1 ∧
    PartialForests.visBoxVal (step1.1.2.1 (Charges.rLast le_rfl)) idx = 1 ∧
    PartialForests.visBoxVal (step1.2.2.1 (Charges.rLast le_rfl)) idx = 2 ∧
    -- At `P₂`: backward slot `0` changes `1 → 2` (and outgoing slot `2` is discarded at terminal).
    PartialForests.visBoxVal (step2.1.2.1 (Charges.rZero le_rfl)) idx = 1 ∧
    PartialForests.visBoxVal (step2.2.2.1 (Charges.rZero le_rfl)) idx = 2 := by
  intro a0 a1 g idx box C L Lfix step1 step2
  have hfix : PartialForests.visBoxVal (Lfix.2.1 (Charges.rLast le_rfl)) idx = 2 := by
    dsimp only [Lfix, Charges.fixDeficitList]
    rw [Function.update_self, PartialForests.visBoxVal_mkVisBox]
    have hsum : (∑ r ∈ Finset.univ.erase (Charges.rLast (d := 3) le_rfl),
        PartialForests.visBoxVal (L.2.1 r) idx) = 1 := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
        (fun r => PartialForests.visBoxVal (L.2.1 r) idx) (Finset.mem_univ (Charges.rLast le_rfl))
      have htot : (∑ r : Fin 3, PartialForests.visBoxVal (L.2.1 r) idx) = 2 := by
        rw [Fin.sum_univ_three]; rfl
      have hlast : PartialForests.visBoxVal (L.2.1 (Charges.rLast le_rfl)) idx = 1 := rfl
      omega
    rw [hsum]; rfl
  have hlast : PartialForests.visBoxVal (L.2.1 (Charges.rLast le_rfl)) idx = 1 := rfl
  have htot3 : PartialForests.ThreeTotal a0 a1 g idx = 3 := rfl
  -- At the terminal the last slot changes from 2 to 1 before deletion.
  have hterminal :
      PartialForests.visBoxVal (step2.1.2.1 (Charges.rZero le_rfl)) idx = 1 ∧
      PartialForests.visBoxVal (step2.2.2.1 (Charges.rZero le_rfl)) idx = 2 ∧
      PartialForests.visBoxVal (step2.1.2.1 (Charges.rLast le_rfl)) idx = 2 ∧
      PartialForests.visBoxVal (step2.2.2.1 (Charges.rLast le_rfl)) idx = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change PartialForests.visBoxVal (PartialForests.visBoxSub (Lfix.2.1 (Charges.rLast le_rfl))) idx = 1
      rw [PartialForests.visBoxVal_visBoxSub_apply, htot3, hfix]
    · change PartialForests.visBoxVal (PartialForests.visBoxSub (L.2.1 (Charges.rLast le_rfl))) idx = 2
      rw [PartialForests.visBoxVal_visBoxSub_apply, htot3, hlast]
    · change PartialForests.visBoxVal (PartialForests.visBoxSub (PartialForests.visBoxSub
        (Lfix.2.1 (Charges.rLast le_rfl)))) idx = 2
      rw [Charges.visBoxSub_visBoxSub, hfix]
    · change PartialForests.visBoxVal (PartialForests.visBoxSub (PartialForests.visBoxSub
        (L.2.1 (Charges.rLast le_rfl)))) idx = 1
      rw [Charges.visBoxSub_visBoxSub, hlast]
  refine ⟨hfix, hlast, ?_, ?_, ?_, ?_, hterminal.1, hterminal.2.1⟩
  · simpa [step1, Charges.transferStepPair, Charges.swapOrdList, Charges.pairLastVec,
      Charges.rZero, Charges.rLast] using hfix
  · simpa [step1, Charges.transferStepPair, Charges.swapOrdList, Charges.pairLastVec,
      Charges.rZero, Charges.rLast] using hlast
  · change PartialForests.visBoxVal (PartialForests.visBoxSub (Lfix.2.1 (Charges.rLast le_rfl))) idx = 1
    rw [PartialForests.visBoxVal_visBoxSub_apply, htot3, hfix]
  · change PartialForests.visBoxVal (PartialForests.visBoxSub (L.2.1 (Charges.rLast le_rfl))) idx = 2
    rw [PartialForests.visBoxVal_visBoxSub_apply, htot3, hlast]

end Paper3.Examples
