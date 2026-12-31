import Paper3.LoadTrim

/-!
# Paper 3, §2.1: Block construction between integer edge loads and `k`-copy instructions

Converts valid integer edge loads with bounded sums into agreeing `k`-copy instructions
(`blockInstAt`, `instOfLoad`) and reads loads back from instructions (`loadOfInst`),
preserving clopen, Borel, and Baire class 1 regularity.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] [Fintype I] (G : ColorGraph V I)

/-! ### Block construction from loads to `k`-copy instructions (§2.1) -/

/-- Purely local block lookup: given `k`, vertex loads `u` at `x`, and neighbor loads `nb i`
at `turn i x`, compute the `k`-copy instructions at `x`. -/
def blockInstAt (k : ℕ) (u : I → ℕ) (nb : I → I → ℕ) : Fin k → Option (I × Fin k) :=
  let e := (Fintype.equivFin I).symm
  fun r =>
    if h : ∃ j : Fin (Fintype.card I),
        prefixSum (fun a => u (e a)) j ≤ r.val ∧
        r.val < prefixSum (fun a => u (e a)) j + u (e j) then
      let j := Classical.choose h
      let i := e j
      let targetIdx := prefixSum (fun a => nb i (e a)) j + (r.val - prefixSum (fun a => u (e a)) j)
      if ht : targetIdx < k then some (i, ⟨targetIdx, ht⟩) else none
    else none

theorem blockInstAt_eq_some_of_mem {k : ℕ} {u : I → ℕ} {nb : I → I → ℕ} {r : Fin k}
    {j : Fin (Fintype.card I)}
    (hlo : prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j ≤ r.val)
    (hhi : r.val < prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j + u ((Fintype.equivFin I).symm j))
    (ht : prefixSum (fun a => nb ((Fintype.equivFin I).symm j) ((Fintype.equivFin I).symm a)) j +
      (r.val - prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j) < k) :
    blockInstAt k u nb r = some ((Fintype.equivFin I).symm j,
      ⟨prefixSum (fun a => nb ((Fintype.equivFin I).symm j) ((Fintype.equivFin I).symm a)) j +
        (r.val - prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j), ht⟩) := by
  have hex : ∃ j' : Fin (Fintype.card I),
      prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j' ≤ r.val ∧
      r.val < prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j' + u ((Fintype.equivFin I).symm j') :=
    ⟨j, hlo, hhi⟩
  have hlt_sum : r.val < ∑ a : Fin (Fintype.card I), u ((Fintype.equivFin I).symm a) :=
    lt_of_lt_of_le hhi (prefixSum_add_le_sum _ j)
  have hj_eq : Classical.choose hex = j := by
    have huniq := existsUnique_interval_of_lt_sum (fun a => u ((Fintype.equivFin I).symm a)) hlt_sum
    exact huniq.unique (Classical.choose_spec hex) ⟨hlo, hhi⟩
  unfold blockInstAt
  rw [dite_eq_left hex]
  dsimp only
  simp only [hj_eq, dite_eq_left ht]

/-- The `k`-copy instruction map built from a load `ℓ` (§2.1). -/
def instOfLoad (k : ℕ) (ℓ : V → I → ℕ) : Inst V I k :=
  fun x => blockInstAt k (ℓ x) (fun i => ℓ (G.turn i x))

theorem instOfLoad_isMatching {k : ℕ} {ℓ : V → I → ℕ}
    (hv : G.ValidLoad ℓ) (_hsum : ∀ x, ∑ i : I, ℓ x i ≤ k) :
    G.IsMatching k (G.instOfLoad k ℓ) := by
  let e := (Fintype.equivFin I).symm
  intro x r i r' hinst
  change blockInstAt k (ℓ x) (fun a => ℓ (G.turn a x)) r = some (i, r') at hinst
  unfold blockInstAt at hinst
  by_cases hex : ∃ j : Fin (Fintype.card I),
      prefixSum (fun a => ℓ x (e a)) j ≤ r.val ∧
      r.val < prefixSum (fun a => ℓ x (e a)) j + ℓ x (e j)
  · rw [dite_eq_left hex] at hinst
    dsimp only at hinst
    set j := Classical.choose hex
    have hj_spec : prefixSum (fun a => ℓ x (e a)) j ≤ r.val ∧
        r.val < prefixSum (fun a => ℓ x (e a)) j + ℓ x (e j) := Classical.choose_spec hex
    by_cases ht : prefixSum (fun a => ℓ (G.turn (e j) x) (e a)) j +
        (r.val - prefixSum (fun a => ℓ x (e a)) j) < k
    · rw [dite_eq_left ht] at hinst
      injection hinst with hir
      obtain ⟨hi, hr'eq⟩ := Prod.mk.inj hir
      have hr' : r'.val = prefixSum (fun a => ℓ (G.turn i x) (e a)) j +
          (r.val - prefixSum (fun a => ℓ x (e a)) j) := by
        rw [← hr'eq]; simp [hi, e]
      have hpos : 0 < ℓ x i := by
        rw [← hi]; change 0 < ℓ x (e j)
        have h1 := hj_spec.1; have h2 := hj_spec.2; omega
      have hact : x ∈ G.active i := by
        by_contra hnot; have := hv.off x i hnot; omega
      refine ⟨hact, ?_⟩
      set y := G.turn i x
      have hsym : ℓ y (e j) = ℓ x (e j) := by rw [hi]; exact hv.symm x i hact
      have hr'_lo : prefixSum (fun a => ℓ y (e a)) j ≤ r'.val := by rw [hr']; omega
      have hr'_hi : r'.val < prefixSum (fun a => ℓ y (e a)) j + ℓ y (e j) := by rw [hr']; omega
      have hback_val : prefixSum (fun a => ℓ (G.turn (e j) y) (e a)) j +
          (r'.val - prefixSum (fun a => ℓ y (e a)) j) = r.val := by
        have hturn : G.turn (e j) y = x := by rw [hi]; exact G.invol i x
        rw [hturn, hr']; omega
      have hback_lt : prefixSum (fun a => ℓ (G.turn (e j) y) (e a)) j +
          (r'.val - prefixSum (fun a => ℓ y (e a)) j) < k := by
        rw [hback_val]; exact r.isLt
      change blockInstAt k (ℓ y) (fun a => ℓ (G.turn a y)) r' = some (i, r)
      rw [blockInstAt_eq_some_of_mem hr'_lo hr'_hi hback_lt]
      congr 1
      exact Prod.ext hi (Fin.ext hback_val)
    · rw [dite_eq_right ht] at hinst; cases hinst
  · rw [dite_eq_right hex] at hinst; cases hinst

theorem instOfLoad_isSome_of_sum_eq {k : ℕ} {ℓ : V → I → ℕ}
    (hv : G.ValidLoad ℓ) (hsum : ∀ y, ∑ i : I, ℓ y i ≤ k) {x : V} (hx : ∑ i : I, ℓ x i = k)
    (r : Fin k) : (G.instOfLoad k ℓ x r).isSome := by
  let e := (Fintype.equivFin I).symm
  have htot : (∑ j : Fin (Fintype.card I), ℓ x (e j)) = k := by
    rw [Equiv.sum_comp e (fun i => ℓ x i), hx]
  have hlt : r.val < ∑ j : Fin (Fintype.card I), ℓ x (e j) := by rw [htot]; exact r.isLt
  obtain ⟨j, ⟨hlo, hhi⟩, _⟩ := existsUnique_interval_of_lt_sum (fun j => ℓ x (e j)) hlt
  have hpos : 0 < ℓ x (e j) := by omega
  have hact : x ∈ G.active (e j) := by
    by_contra hnot; have := hv.off x (e j) hnot; omega
  have hsym : ℓ (G.turn (e j) x) (e j) = ℓ x (e j) := hv.symm x (e j) hact
  have hlt_y : prefixSum (fun a => ℓ (G.turn (e j) x) (e a)) j +
      (r.val - prefixSum (fun a => ℓ x (e a)) j) < k := by
    have h1 : prefixSum (fun a => ℓ (G.turn (e j) x) (e a)) j + ℓ (G.turn (e j) x) (e j) ≤
        ∑ a : Fin (Fintype.card I), ℓ (G.turn (e j) x) (e a) :=
      prefixSum_add_le_sum _ j
    have h2 : (∑ a : Fin (Fintype.card I), ℓ (G.turn (e j) x) (e a)) ≤ k := by
      rw [Equiv.sum_comp e]; exact hsum (G.turn (e j) x)
    omega
  change (blockInstAt k (ℓ x) (fun a => ℓ (G.turn a x)) r).isSome
  rw [blockInstAt_eq_some_of_mem hlo hhi hlt_y]
  rfl

theorem instOfLoad_lc (k : ℕ) {ℓ : V → I → ℕ} (hlc : IsLocallyConstant ℓ) :
    IsLocallyConstant (G.instOfLoad k ℓ) := by
  have hpair : IsLocallyConstant (fun x => (ℓ x, fun i => ℓ (G.turn i x))) :=
    hlc.prodMk (locallyConstant_pi fun i => hlc.comp_continuous (G.turn i).continuous)
  exact hpair.comp fun p => blockInstAt k p.1 p.2

theorem instOfLoad_borel [MeasurableSpace V] [BorelSpace V] (k : ℕ) {ℓ : V → I → ℕ}
    (hb : IsBorelMap ℓ) : IsBorelMap (G.instOfLoad k ℓ) := by
  have hnb : IsBorelMap (fun x (i : I) => ℓ (G.turn i x)) := by
    apply isBorelMap_pi
    intro i v
    have hpre : (fun x => ℓ (G.turn i x)) ⁻¹' {v} = (G.turn i) ⁻¹' (ℓ ⁻¹' {v}) := rfl
    rw [hpre]
    exact (G.turn i).continuous.measurable (hb v)
  have hpair : IsBorelMap (fun x => (ℓ x, fun i => ℓ (G.turn i x))) := by
    rintro ⟨u, nb⟩
    have hpre : (fun x => (ℓ x, fun i => ℓ (G.turn i x))) ⁻¹' {(u, nb)} =
        (ℓ ⁻¹' {u}) ∩ ((fun x i => ℓ (G.turn i x)) ⁻¹' {nb}) := by
      ext x; simp
    rw [hpre]
    exact (hb u).inter (hnb nb)
  exact hpair.comp_of_lc fun p => blockInstAt k p.1 p.2

theorem instOfLoad_baire (k : ℕ) {ℓ : V → I → ℕ} (hb : BaireOne ℓ) :
    BaireOne (G.instOfLoad k ℓ) := by
  obtain ⟨a, ha, hlim⟩ := hb
  refine ⟨fun n => G.instOfLoad k (a n), fun n => G.instOfLoad_lc k (ha n), fun x => ?_⟩
  have hall : ∀ᶠ n in atTop, a n x = ℓ x ∧ ∀ i : I, a n (G.turn i x) = ℓ (G.turn i x) :=
    (hlim x).and (eventually_all.mpr fun i => hlim (G.turn i x))
  filter_upwards [hall] with n ⟨h0, h1⟩
  simp only [instOfLoad, h0, h1]

/-! ### Extracting loads from instructions (§2.1) -/

/-- Read the edge load of a `k`-copy instruction map at vertex `x` and color `i`. -/
def loadOfInst {k : ℕ} (inst : Inst V I k) (x : V) (i : I) : ℕ :=
  (Finset.univ.filter fun r : Fin k => (inst x r).map Prod.fst = some i).card

omit [Fintype I] in
theorem loadOfInst_valid {k : ℕ} {inst : Inst V I k} (hm : G.IsMatching k inst) :
    G.ValidLoad (loadOfInst inst) := by
  refine ⟨?_, ?_⟩
  · intro x i hnot
    simp only [loadOfInst, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ h
    cases hi : inst x r with
    | none => simp [hi] at h
    | some p =>
      simp [hi] at h
      subst h
      exact hnot (hm x r p.1 p.2 hi).1
  · intro x i hact
    simp only [loadOfInst]
    refine Finset.card_bij (fun r _ =>
      match inst (G.turn i x) r with
      | some (_, r') => r'
      | none => r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      cases hp : inst (G.turn i x) r with
      | none => simp [hp] at hr
      | some p =>
        simp [hp] at hr
        have hback := (hm (G.turn i x) r p.1 p.2 hp).2
        rw [hr, G.invol] at hback
        simp [hback]
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      cases hp1 : inst (G.turn i x) r1 with
      | none => simp [hp1] at hr1
      | some p1 =>
        cases hp2 : inst (G.turn i x) r2 with
        | none => simp [hp2] at hr2
        | some p2 =>
          simp [hp1] at hr1; simp [hp2] at hr2
          simp only [hp1, hp2] at heq
          have hb1 := (hm (G.turn i x) r1 p1.1 p1.2 hp1).2
          have hb2 := (hm (G.turn i x) r2 p2.1 p2.2 hp2).2
          rw [hr1, G.invol, heq] at hb1
          rw [hr2, G.invol] at hb2
          have h := hb1.symm.trans hb2
          injection h with h'
          exact congrArg Prod.snd h'
    · intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      cases hp : inst x r' with
      | none => simp [hp] at hr'
      | some p =>
        simp [hp] at hr'
        subst hr'
        have hfwd := (hm x r' p.1 p.2 hp).2
        refine ⟨p.2, ?_, ?_⟩
        · simp [hfwd]
        · simp [hfwd]

omit [TopologicalSpace V] in
theorem sum_loadOfInst {k : ℕ} (inst : Inst V I k) (x : V) :
    ∑ i : I, loadOfInst inst x i = (Finset.univ.filter fun r : Fin k => (inst x r).isSome).card := by
  simp only [loadOfInst]
  rw [← Finset.card_biUnion]
  · congr 1
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    cases inst x r <;> simp
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have := hi.symm.trans hj
    exact hij (Option.some.inj this)

omit [TopologicalSpace V] in
theorem sum_loadOfInst_le {k : ℕ} (inst : Inst V I k) (x : V) :
    ∑ i : I, loadOfInst inst x i ≤ k := by
  rw [sum_loadOfInst]
  exact (Finset.card_le_univ _).trans (by simp)

omit [TopologicalSpace V] in
theorem loadOfInst_le {k : ℕ} (inst : Inst V I k) (x : V) (i : I) :
    loadOfInst inst x i ≤ k :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sum_loadOfInst_le inst x)

theorem loadOfInst_coversLoad {s : Bool} {k : ℕ} {inst : Inst V I k} (hc : G.CoversSide s k inst) :
    G.CoversLoad s k (loadOfInst inst) := by
  refine ⟨G.loadOfInst_valid hc.1, ?_, fun x _ => sum_loadOfInst_le inst x⟩
  intro x hx
  rw [sum_loadOfInst]
  have h : (Finset.univ.filter fun r : Fin k => (inst x r).isSome) = Finset.univ := by
    ext r; simp [hc.2 x r hx]
  rw [h]; simp

theorem loadOfInst_perfectLoad {k : ℕ} {inst : Inst V I k} (hp : G.IsPerfect k inst) :
    G.PerfectLoad k (loadOfInst inst) := by
  refine ⟨G.loadOfInst_valid hp.1, fun x => ?_⟩
  rw [sum_loadOfInst]
  have h : (Finset.univ.filter fun r : Fin k => (inst x r).isSome) = Finset.univ := by
    ext r; simp [hp.2 x r]
  rw [h]; simp

omit [Fintype I] in
theorem loadOfInst_lc {k : ℕ} {inst : Inst V I k} (hlc : IsLocallyConstant inst) :
    IsLocallyConstant (loadOfInst inst) :=
  hlc.comp fun f i => (Finset.univ.filter fun r : Fin k => (f r).map Prod.fst = some i).card

omit [TopologicalSpace V] in
theorem loadOfInst_borel [MeasurableSpace V] {k : ℕ} {inst : Inst V I k} (hb : IsBorelMap inst) :
    IsBorelMap (loadOfInst inst) :=
  hb.comp_of_lc fun f i => (Finset.univ.filter fun r : Fin k => (f r).map Prod.fst = some i).card

omit [Fintype I] in
theorem loadOfInst_baire {k : ℕ} {inst : Inst V I k} (hb : BaireOne inst) :
    BaireOne (loadOfInst inst) :=
  hb.comp fun f i => (Finset.univ.filter fun r : Fin k => (f r).map Prod.fst = some i).card


end ColorGraph
end Paper3
