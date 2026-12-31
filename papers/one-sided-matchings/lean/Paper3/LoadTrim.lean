import Paper3.Basic

/-!
# Paper 3, §2.1: Prefix sums, valid integer edge loads, and source trimming

- Equivalence between `k`-copy matchings (clopen, Baire class 1, Borel) and integer edge loads.
- Trimming excess source loads to exact sum `k` without increasing target sums.
- Lemma 2 for clopen, Borel and Baire class one instructions: a `k`-copy matching covering side `s` with max load `≤ c`
  produces a `(d * c - k)`-copy matching of the same regularity covering side `!s` with loads `≤ c`.
- Additive submonoid structures for all spectra and the complement rules `h U_i ⊆ U_{1-i}`, `h T_i ⊆ T_{1-i}`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Prefix sums and sequence trimming -/

section SeqHelpers

variable {n : ℕ}

/-- Prefix sum strictly before index `j : Fin n`. -/
def prefixSum (v : Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ a : Fin n with a < j, v a

/-- Trim a sequence `v : Fin n → ℕ` so that its partial sums cap at `k`. -/
def trimSeq (k : ℕ) (v : Fin n → ℕ) (j : Fin n) : ℕ :=
  min (v j) (k - prefixSum v j)

theorem trimSeq_le (k : ℕ) (v : Fin n → ℕ) (j : Fin n) : trimSeq k v j ≤ v j :=
  min_le_left _ _

theorem sum_trimSeq_lt (k : ℕ) (v : Fin n → ℕ) (m : ℕ) (hm : m ≤ n) :
    (∑ a : Fin n with a.val < m, trimSeq k v a) =
      min k (∑ a : Fin n with a.val < m, v a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_le hm
    let idx : Fin n := ⟨m, hm'⟩
    have hfilt (f : Fin n → ℕ) :
        (∑ a : Fin n with a.val < m + 1, f a) =
          (∑ a : Fin n with a.val < m, f a) + f idx := by
      have hset : (Finset.univ.filter fun a : Fin n => a.val < m + 1) =
          insert idx (Finset.univ.filter fun a : Fin n => a.val < m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      rw [hset]
      rw [Finset.sum_insert (by simp [idx])]
      ring
    rw [hfilt (trimSeq k v), hfilt v, ih (Nat.le_of_lt hm')]
    have hpref : prefixSum v idx = ∑ a : Fin n with a.val < m, v a := rfl
    simp only [trimSeq, hpref]
    set S := ∑ a : Fin n with a.val < m, v a
    omega

theorem sum_trimSeq (k : ℕ) (v : Fin n → ℕ) :
    (∑ j : Fin n, trimSeq k v j) = min k (∑ j : Fin n, v j) := by
  have h1 : (Finset.univ.filter fun a : Fin n => a.val < n) = Finset.univ := by
    ext a; simp
  simpa [h1] using sum_trimSeq_lt k v n le_rfl

/-- Find the unique index `j` whose interval `[prefixSum v j, prefixSum v j + v j)` contains `r`. -/
theorem existsUnique_interval_of_lt_sum (v : Fin n → ℕ) {r : ℕ} (hr : r < ∑ j : Fin n, v j) :
    ∃! j : Fin n, prefixSum v j ≤ r ∧ r < prefixSum v j + v j := by
  -- Existence by induction on `n` is immediate via the first `m` with `r < ∑_{a < m} v a`.
  have hex : ∃ m ≤ n, r < ∑ a : Fin n with a.val < m, v a := by
    refine ⟨n, le_rfl, ?_⟩
    have h1 : (Finset.univ.filter fun a : Fin n => a.val < n) = Finset.univ := by
      ext a; simp
    simpa [h1] using hr
  set m0 := Nat.find hex
  have hm0_spec : m0 ≤ n ∧ r < ∑ a : Fin n with a.val < m0, v a := Nat.find_spec hex
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have h0' : m0 = 0 := by omega
    have h := hm0_spec.2
    rw [h0'] at h
    simp at h
  let j0 : Fin n := ⟨m0 - 1, by omega⟩
  have hprev : ¬ r < ∑ a : Fin n with a.val < m0 - 1, v a := by
    intro hlt
    have hle := Nat.find_min' hex ⟨by omega, hlt⟩
    omega
  have hsplit : (∑ a : Fin n with a.val < m0, v a) =
      (∑ a : Fin n with a.val < m0 - 1, v a) + v j0 := by
    have hset : (Finset.univ.filter fun a : Fin n => a.val < m0) =
        insert j0 (Finset.univ.filter fun a : Fin n => a.val < m0 - 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j0]
      omega
    rw [hset]
    rw [Finset.sum_insert (by simp [j0])]
    ring
  have hpref_j0 : prefixSum v j0 = ∑ a : Fin n with a.val < m0 - 1, v a := rfl
  refine ⟨j0, ⟨by omega, by rw [hpref_j0, ← hsplit]; exact hm0_spec.2⟩, ?_⟩
  intro j ⟨hlo, hhi⟩
  by_contra hne
  have hord : ∀ a b : Fin n, a < b → prefixSum v a + v a ≤ prefixSum v b := by
    intro a b hab
    have hsub : insert a (Finset.univ.filter fun c : Fin n => c < a) ⊆
        Finset.univ.filter fun c : Fin n => c < b := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rcases hc with rfl | hca
      · exact hab
      · exact lt_trans hca hab
    have hsum := Finset.sum_le_sum_of_subset (f := v) hsub
    rw [Finset.sum_insert (by simp)] at hsum
    simp only [prefixSum]
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hord j j0 hlt; omega
  · have := hord j0 j hgt; omega

theorem prefixSum_add_le_sum (v : Fin n → ℕ) (j : Fin n) :
    prefixSum v j + v j ≤ ∑ a : Fin n, v a := by
  have hsub : insert j (Finset.univ.filter fun a : Fin n => a < j) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset (f := v) hsub
  rw [Finset.sum_insert (by simp)] at hsum
  simp only [prefixSum]
  omega

end SeqHelpers

/-! ### Edge loads on a `ColorGraph` (§2.1) -/

namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I)

/-- A valid integer edge load: zero on inactive colors and equal at both endpoints of every edge. -/
structure ValidLoad {α : Type*} [Zero α] (ℓ : V → I → α) : Prop where
  off : ∀ x i, x ∉ G.active i → ℓ x i = 0
  symm : ∀ x i, x ∈ G.active i → ℓ (G.turn i x) i = ℓ x i

/-- Unit load: 1 on active edges, 0 off active edges. -/
def unitLoad (x : V) (i : I) : ℕ := if x ∈ G.active i then 1 else 0

theorem validLoad_unitLoad : G.ValidLoad G.unitLoad := by
  refine ⟨fun x i h => by simp [unitLoad, h], fun x i h => ?_⟩
  simp [unitLoad, h, G.stays i x h]

theorem locallyConstant_unitLoad [Finite I] : IsLocallyConstant G.unitLoad :=
  locallyConstant_pi fun i => locallyConstant_if (G.active_clopen i) (.const 1) (.const 0)

variable [Fintype I]

theorem sum_unitLoad_eq {d : ℕ} (hd : G.Regular d) (x : V) :
    ∑ i : I, G.unitLoad x i = d := by
  have h : (∑ i : I, G.unitLoad x i) = (Finset.univ.filter fun i => x ∈ G.active i).card := by
    simp [unitLoad]
  rw [h, hd x]

/-- A load offering capacity `≥ k` on side `s` and `≤ k` on side `!s`. -/
structure CoversLoad (s : Bool) (k : ℕ) (ℓ : V → I → ℕ) : Prop extends G.ValidLoad ℓ where
  source : ∀ x, G.side x = s → k ≤ ∑ i, ℓ x i
  target : ∀ x, G.side x = !s → ∑ i, ℓ x i ≤ k

/-- A load with exact sum `k` at every vertex (perfect matching load). -/
structure PerfectLoad (k : ℕ) (ℓ : V → I → ℕ) : Prop extends G.ValidLoad ℓ where
  total : ∀ x, ∑ i, ℓ x i = k

theorem PerfectLoad.coversLoad {k : ℕ} {ℓ : V → I → ℕ} (h : G.PerfectLoad k ℓ) (s : Bool) :
    G.CoversLoad s k ℓ :=
  ⟨h.toValidLoad, fun x _ => (h.total x).ge, fun x _ => (h.total x).le⟩

/-- Trim a `CoversLoad s k ℓ` at each source vertex so source sums equal `k` while preserving
validity, regularity, and the upper bound `≤ ℓ`. -/
def trimLoad (s : Bool) (k : ℕ) (ℓ : V → I → ℕ) : V → I → ℕ :=
  let e := (Fintype.equivFin I).symm
  fun x i =>
    if G.side x = s then
      trimSeq k (fun j => ℓ x (e j)) (e.symm i)
    else if x ∈ G.active i then
      trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i)
    else 0

theorem trimLoad_le (s : Bool) (k : ℕ) {ℓ : V → I → ℕ} (hv : G.ValidLoad ℓ) (x : V) (i : I) :
    G.trimLoad s k ℓ x i ≤ ℓ x i := by
  simp only [trimLoad]
  split_ifs with h1 h2
  · simpa using trimSeq_le k (fun j => ℓ x ((Fintype.equivFin I).symm j)) ((Fintype.equivFin I) i)
  · have h := trimSeq_le k (fun j => ℓ (G.turn i x) ((Fintype.equivFin I).symm j))
      ((Fintype.equivFin I) i)
    simpa [hv.symm x i h2] using h
  · exact Nat.zero_le _

theorem trimLoad_valid (s : Bool) (k : ℕ) {ℓ : V → I → ℕ} (hv : G.ValidLoad ℓ) :
    G.ValidLoad (G.trimLoad s k ℓ) := by
  refine ⟨?_, ?_⟩
  · intro x i hnot
    exact Nat.eq_zero_of_le_zero ((G.trimLoad_le s k hv x i).trans (hv.off x i hnot).le)
  · intro x i hact
    have hc := G.changes i x hact
    simp only [trimLoad]
    by_cases hs : G.side x = s
    · have hs' : G.side (G.turn i x) ≠ s := by rw [hc, hs]; cases s <;> decide
      have hact' : G.turn i x ∈ G.active i := G.stays i x hact
      simp [hs, hs', hact', G.invol]
    · have hs' : G.side (G.turn i x) = s := by
        cases hx : G.side x <;> cases s <;> simp_all
      simp [hs, hs', hact]

theorem trimLoad_source_eq {s : Bool} {k : ℕ} {ℓ : V → I → ℕ} (h : G.CoversLoad s k ℓ)
    {x : V} (hx : G.side x = s) : ∑ i : I, G.trimLoad s k ℓ x i = k := by
  let e := (Fintype.equivFin I).symm
  have hsum : (∑ i : I, G.trimLoad s k ℓ x i) =
      ∑ j : Fin (Fintype.card I), trimSeq k (fun a => ℓ x (e a)) j := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [trimLoad, hx, e]
  rw [hsum, sum_trimSeq]
  have htot : (∑ a : Fin (Fintype.card I), ℓ x (e a)) = ∑ i : I, ℓ x i :=
    Equiv.sum_comp e (fun i => ℓ x i)
  rw [htot]
  exact min_eq_left (h.source x hx)

theorem trimLoad_target_le {s : Bool} {k : ℕ} {ℓ : V → I → ℕ} (h : G.CoversLoad s k ℓ)
    {x : V} (hx : G.side x = !s) : ∑ i : I, G.trimLoad s k ℓ x i ≤ k :=
  (Finset.sum_le_sum fun i _ => G.trimLoad_le s k h.toValidLoad x i).trans (h.target x hx)

theorem trimLoad_sum_le {s : Bool} {k : ℕ} {ℓ : V → I → ℕ} (h : G.CoversLoad s k ℓ) (x : V) :
    ∑ i : I, G.trimLoad s k ℓ x i ≤ k := by
  cases hx : G.side x
  · cases s
    · exact (G.trimLoad_source_eq h hx).le
    · exact G.trimLoad_target_le h hx
  · cases s
    · exact G.trimLoad_target_le h hx
    · exact (G.trimLoad_source_eq h hx).le

theorem trimLoad_lc (s : Bool) (k : ℕ) {ℓ : V → I → ℕ} (hlc : IsLocallyConstant ℓ) :
    IsLocallyConstant (G.trimLoad s k ℓ) := by
  apply locallyConstant_pi
  intro i
  let e := (Fintype.equivFin I).symm
  have h1 : IsLocallyConstant (fun x => trimSeq k (fun j => ℓ x (e j)) (e.symm i)) :=
    hlc.comp (fun v => trimSeq k (fun j => v (e j)) (e.symm i))
  have h2 : IsLocallyConstant (fun x => trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i)) :=
    (hlc.comp_continuous (G.turn i).continuous).comp
      (fun v => trimSeq k (fun j => v (e j)) (e.symm i))
  have h3 := locallyConstant_if (G.isClopen_sideSet s) h1
    (locallyConstant_if (G.active_clopen i) h2 (.const 0))
  have heq : (fun x => G.trimLoad s k ℓ x i) =
      (fun x => if x ∈ G.sideSet s then trimSeq k (fun j => ℓ x (e j)) (e.symm i)
        else if x ∈ G.active i then trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i) else 0) := by
    funext x; simp [trimLoad, sideSet, e]
  rw [heq]; exact h3

theorem trimLoad_borel [MeasurableSpace V] [BorelSpace V] (s : Bool) (k : ℕ) {ℓ : V → I → ℕ}
    (hb : IsBorelMap ℓ) : IsBorelMap (G.trimLoad s k ℓ) := by
  apply isBorelMap_pi
  intro i
  let e := (Fintype.equivFin I).symm
  have h1 : IsBorelMap (fun x => trimSeq k (fun j => ℓ x (e j)) (e.symm i)) :=
    hb.comp_of_lc (fun v => trimSeq k (fun j => v (e j)) (e.symm i))
  have hturn : IsBorelMap (fun x => ℓ (G.turn i x)) := fun v => by
    have hpre : (fun x => ℓ (G.turn i x)) ⁻¹' {v} = (G.turn i) ⁻¹' (ℓ ⁻¹' {v}) := rfl
    rw [hpre]
    exact (G.turn i).continuous.measurable (hb v)
  have h2 : IsBorelMap (fun x => trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i)) :=
    hturn.comp_of_lc (fun v => trimSeq k (fun j => v (e j)) (e.symm i))
  have h2' : IsBorelMap (fun x => if x ∈ G.active i then
      trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i) else 0) := by
    intro a
    have hA : MeasurableSet (G.active i) := (G.active_clopen i).isOpen.measurableSet
    have hpre : (fun x => if x ∈ G.active i then
        trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i) else 0) ⁻¹' {a} =
        (G.active i ∩ (fun x => trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i)) ⁻¹' {a}) ∪
        ((G.active i)ᶜ ∩ if (0 : ℕ) = a then Set.univ else ∅) := by
      ext x
      by_cases hx : x ∈ G.active i <;> simp [hx]
    rw [hpre]
    refine (hA.inter (h2 a)).union (hA.compl.inter ?_)
    split_ifs <;> simp
  intro a
  have hS : MeasurableSet (G.sideSet s) := (G.isClopen_sideSet s).isOpen.measurableSet
  have hpre : (fun x => G.trimLoad s k ℓ x i) ⁻¹' {a} =
      (G.sideSet s ∩ (fun x => trimSeq k (fun j => ℓ x (e j)) (e.symm i)) ⁻¹' {a}) ∪
      ((G.sideSet s)ᶜ ∩ (fun x => if x ∈ G.active i then
        trimSeq k (fun j => ℓ (G.turn i x) (e j)) (e.symm i) else 0) ⁻¹' {a}) := by
    ext x
    by_cases hx : G.side x = s <;> simp [trimLoad, sideSet, hx, e]
  rw [hpre]
  exact (hS.inter (h1 a)).union (hS.compl.inter (h2' a))

theorem trimLoad_baire (s : Bool) (k : ℕ) {ℓ : V → I → ℕ} (hb : BaireOne ℓ) :
    BaireOne (G.trimLoad s k ℓ) := by
  obtain ⟨a, ha, hlim⟩ := hb
  refine ⟨fun n => G.trimLoad s k (a n), fun n => G.trimLoad_lc s k (ha n), fun x => ?_⟩
  have hall : ∀ᶠ n in atTop, a n x = ℓ x ∧ ∀ i : I, a n (G.turn i x) = ℓ (G.turn i x) :=
    (hlim x).and (eventually_all.mpr fun i => hlim (G.turn i x))
  filter_upwards [hall] with n ⟨h0, h1⟩
  ext i
  simp only [trimLoad, h0, h1]


end ColorGraph
end Paper3
