import Paper3.TreeSpace

/-!
# Paper 3, Appendix A.3: Half-trees, canonical move repair, and non-periodic bit strategy

Defines `sqBit` (`not_eventually_periodic_sqBit`), `HalfRoot`, `EdgeKind`, `Move`, canonical
legal extension `extendOrFallback`, half-tree assembly `halfBuildPref`/`halfBuild`, and the
non-periodic bit strategy `sqMoves` (`halfBuild_sqMoves_bit`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

/-! ### Non-eventually-periodic bit sequence (positive square indicators, Appendix A.3) -/

/-- Indicator of positive square indices: `sqBit r = true` iff `r + 1` is a perfect square. -/
def sqBit (r : ℕ) : Bool :=
  decide (∃ m ≤ r + 1, m * m = r + 1)

theorem sqBit_true_iff (r : ℕ) : sqBit r = true ↔ ∃ m : ℕ, m * m = r + 1 := by
  simp only [sqBit, decide_eq_true_eq]
  constructor
  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_, hm⟩
    by_cases hm0 : m = 0
    · subst hm0; simp at hm
    · have : m ≤ m * m := Nat.le_mul_self m
      omega

theorem not_eventually_periodic_sqBit :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, sqBit (n + p) = sqBit n := by
  rintro ⟨N, p, hp, hper⟩
  let m := max (N + 1) (p + 1)
  have hm1 : 1 ≤ m := by omega
  have hmN : N ≤ m * m - 1 := by
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  have hn_sq : sqBit (m * m - 1) = true := by
    rw [sqBit_true_iff]
    refine ⟨m, ?_⟩
    have : 1 ≤ m * m := Nat.mul_le_mul hm1 hm1
    omega
  have hnp_sq : sqBit (m * m - 1 + p) = true := (hper (m * m - 1) hmN).trans hn_sq
  rw [sqBit_true_iff] at hnp_sq
  obtain ⟨q, hq⟩ := hnp_sq
  have h1 : 1 ≤ m * m := Nat.mul_le_mul hm1 hm1
  have hq_eq : q * q = m * m + p := by omega
  have hqm : m < q := by nlinarith
  have hq1 : m + 1 ≤ q := hqm
  have hsq : (m + 1) * (m + 1) ≤ q * q := Nat.mul_le_mul hq1 hq1
  have : 2 * m + 1 ≤ p := by nlinarith
  omega

/-! ### Edge kinds, half-tree roots, and move alphabet -/

/-- Root data for one half of a tree across a distinguished edge `col`. -/
structure HalfRoot {d : ℕ} (spec : TreeSpec d) where
  col : spec.Col
  me : spec.VType
  opp : spec.VType
  mark : spec.E
  hex : ∃ st ∈ spec.allowedStar, st.1 = me ∧ st.2 col = Sum.inr (opp, mark)

/-- An edge kind of `spec` oriented from side `s` (`src`) to side `!s` (`tgt`). -/
structure EdgeKind {d : ℕ} (spec : TreeSpec d) (s : Bool) where
  col : spec.Col
  src : spec.VType
  tgt : spec.VType
  mark : spec.E
  hsrc : spec.side src = s
  htgt : spec.side tgt = !s
  hex : ∃ st ∈ spec.allowedStar, st.1 = src ∧ st.2 col = Sum.inr (tgt, mark)

namespace EdgeKind

variable {d : ℕ} {spec : TreeSpec d} {s : Bool}

def half0 (κ : EdgeKind spec s) : HalfRoot spec :=
  ⟨κ.col, κ.src, κ.tgt, κ.mark, κ.hex⟩

def half1 (κ : EdgeKind spec s) : HalfRoot spec :=
  ⟨κ.col, κ.tgt, κ.src, κ.mark, by
    obtain ⟨st, hst, hsrc, hcol⟩ := κ.hex
    obtain ⟨st', hst', htgt, hcol'⟩ := spec.star_extend st hst κ.col κ.tgt κ.mark hcol
    exact ⟨st', hst', htgt, hsrc ▸ hcol'⟩⟩

end EdgeKind

/-- Move in round `r` of an edge game: assigns a candidate `(star, freeBit)` to every word in the `r`-ball. -/
abbrev Move {d : ℕ} (spec : TreeSpec d) :=
  Σ r : ℕ, (RWord.ballFinset (Col := spec.Col) r → spec.StarData × Bool)

/-! ### Canonical legal half-tree builder (`halfBuildPref` / `halfBuild`) -/

/-- Non-dependent fallback star extender for canonical move repair. -/
def extendOrFallback {d : ℕ} (spec : TreeSpec d) (hr : HalfRoot spec)
    (sPar : spec.StarData) (c : spec.Col) (t' : spec.VType) (e' : spec.E) : spec.StarData :=
  if h : sPar ∈ spec.allowedStar ∧ sPar.2 c = Sum.inr (t', e') then
    Classical.choose (spec.star_extend sPar h.1 c t' e' h.2)
  else Classical.choose hr.hex

theorem extendOrFallback_spec {d : ℕ} (spec : TreeSpec d) (hr : HalfRoot spec)
    {sPar : spec.StarData} {c : spec.Col} {t' : spec.VType} {e' : spec.E}
    (hmem : sPar ∈ spec.allowedStar) (hcol : sPar.2 c = Sum.inr (t', e')) :
    let st := spec.extendOrFallback hr sPar c t' e'
    st ∈ spec.allowedStar ∧ st.1 = t' ∧ st.2 c = Sum.inr (sPar.1, e') := by
  have h : sPar ∈ spec.allowedStar ∧ sPar.2 c = Sum.inr (t', e') := ⟨hmem, hcol⟩
  simp only [extendOrFallback, dite_eq_left h]
  exact Classical.choose_spec (spec.star_extend sPar hmem c t' e' hcol)

/-- Build depth `n` of a valid half-tree rooted at `hr` using only moves `0 .. n`.
Invalid moves are canonically repaired by `extendOrFallback`, so every play yields a valid tree. -/
def halfBuildPref {d : ℕ} (spec : TreeSpec d) (hr : HalfRoot spec) :
    (n : ℕ) → (Fin (n + 1) → Move spec) → (w : RWord spec.Col) → w.1.length = n →
      Option (spec.StarData × spec.E × Bool)
  | 0, pref, w, hlen =>
    let m := pref ⟨0, Nat.zero_lt_succ 0⟩
    if hm : m.1 = 0 then
      let p := m.2 ⟨w, RWord.mem_ballFinset (by omega)⟩
      if p.1 ∈ spec.allowedStar ∧ p.1.1 = hr.me ∧ p.1.2 hr.col = Sum.inr (hr.opp, hr.mark) then
        some (p.1, default, p.2)
      else some (Classical.choose hr.hex, default, false)
    else some (Classical.choose hr.hex, default, false)
  | n + 1, pref, w, hlen =>
    if w.1.head? = some hr.col then none
    else
      have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hlen]; simp
      match halfBuildPref spec hr n (fun j => pref ⟨j.1, by omega⟩) w.parent hparlen with
      | none => none
      | some (sPar, _, _) =>
        match w.1.getLast? with
        | none => none
        | some c =>
          match sPar.2 c with
          | Sum.inl () => none
          | Sum.inr (t', e') =>
            let m := pref ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
            let fb := spec.extendOrFallback hr sPar c t' e'
            if hm : m.1 = n + 1 then
              let p := m.2 ⟨w, RWord.mem_ballFinset (by omega)⟩
              if p.1 ∈ spec.allowedStar ∧ p.1.1 = t' ∧ p.1.2 c = Sum.inr (sPar.1, e') then
                some (p.1, e', p.2)
              else some (fb, e', false)
            else some (fb, e', false)

/-- Full half-tree built from an infinite move sequence `a : ℕ → Move spec`. -/
def halfBuild {d : ℕ} (spec : TreeSpec d) (hr : HalfRoot spec)
    (a : ℕ → Move spec) (w : RWord spec.Col) : Option (spec.StarData × spec.E × Bool) :=
  halfBuildPref spec hr w.1.length (fun j => a j.1) w rfl

section HalfProps

variable {d : ℕ} (spec : TreeSpec d)

theorem halfBuildPref_ext (hr : HalfRoot spec)
    (n : ℕ) (p₁ p₂ : Fin (n + 1) → Move spec) (w : RWord spec.Col) (hlen : w.1.length = n)
    (h : ∀ j, p₁ j = p₂ j) :
    halfBuildPref spec hr n p₁ w hlen = halfBuildPref spec hr n p₂ w hlen :=
  congrArg (fun p => halfBuildPref spec hr n p w hlen) (funext h)

theorem halfBuildPref_cast (hr : HalfRoot spec) {n₁ n₂ : ℕ} (heq : n₁ = n₂)
    (a : ℕ → Move spec) (w : RWord spec.Col) (h1 : w.1.length = n₁) (h2 : w.1.length = n₂) :
    halfBuildPref spec hr n₁ (fun j => a j.1) w h1 =
      halfBuildPref spec hr n₂ (fun j => a j.1) w h2 := by
  subst heq; rfl

theorem halfBuild_head_col (hr : HalfRoot spec) (a : ℕ → Move spec) {w : RWord spec.Col}
    (hh : w.1.head? = some hr.col) : halfBuild spec hr a w = none := by
  have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h0 => by rw [h0] at hh; simp at hh)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold halfBuild
  rw [spec.halfBuildPref_cast hr hn a w rfl hn]
  simp [halfBuildPref, hh]

theorem halfBuild_nil (hr : HalfRoot spec) (a : ℕ → Move spec) :
    ∃ st bit, halfBuild spec hr a RWord.nil = some (st, default, bit) ∧
      st ∈ spec.allowedStar ∧ st.1 = hr.me ∧ st.2 hr.col = Sum.inr (hr.opp, hr.mark) := by
  change ∃ st bit, halfBuildPref spec hr 0 (fun j => a j.1) RWord.nil rfl = some (st, default, bit) ∧ _
  simp only [halfBuildPref]
  split_ifs with hm hok
  · exact ⟨_, _, rfl, hok.1, hok.2.1, hok.2.2⟩
  · have hc := Classical.choose_spec hr.hex
    exact ⟨_, _, rfl, hc.1, hc.2.1, hc.2.2⟩
  · have hc := Classical.choose_spec hr.hex
    exact ⟨_, _, rfl, hc.1, hc.2.1, hc.2.2⟩

theorem halfBuild_step_eq (hr : HalfRoot spec) (a : ℕ → Move spec) {n : ℕ} {w : RWord spec.Col}
    (hn : w.1.length = n + 1) :
    halfBuild spec hr a w =
      if w.1.head? = some hr.col then none
      else
        match halfBuild spec hr a w.parent with
        | none => none
        | some (sPar, _, _) =>
          match w.1.getLast? with
          | none => none
          | some c =>
            match sPar.2 c with
            | Sum.inl () => none
            | Sum.inr (t', e') =>
              let m := a (n + 1)
              let fb := spec.extendOrFallback hr sPar c t' e'
              if hm : m.1 = n + 1 then
                let p := m.2 ⟨w, RWord.mem_ballFinset (by omega)⟩
                if p.1 ∈ spec.allowedStar ∧ p.1.1 = t' ∧ p.1.2 c = Sum.inr (sPar.1, e') then
                  some (p.1, e', p.2)
                else some (fb, e', false)
              else some (fb, e', false) := by
  have hpl : w.parent.1.length = n := by rw [RWord.parent_length, hn]; simp
  unfold halfBuild
  rw [spec.halfBuildPref_cast hr hn a w rfl hn, spec.halfBuildPref_cast hr hpl a w.parent rfl hpl]
  rfl

theorem halfBuild_mem_allowed (hr : HalfRoot spec) (a : ℕ → Move spec) :
    ∀ (n : ℕ) (w : RWord spec.Col), w.1.length = n →
      ∀ st e bit, halfBuild spec hr a w = some (st, e, bit) → st ∈ spec.allowedStar := by
  intro n
  induction n with
  | zero =>
    intro w hlen st e bit h
    have hw0 : w = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    subst hw0
    obtain ⟨st₀, bit₀, h0, hmem, _, _⟩ := spec.halfBuild_nil hr a
    rw [h0] at h
    have : st = st₀ := (congrArg Prod.fst (Option.some.inj h)).symm
    rwa [this]
  | succ n ih =>
    intro w hlen st e bit h
    rw [spec.halfBuild_step_eq hr a hlen] at h
    by_cases hh : w.1.head? = some hr.col
    · simp [hh] at h
    · simp only [hh, ↓reduceIte] at h
      cases hpar : halfBuild spec hr a w.parent with
      | none => simp [hpar] at h
      | some pPar =>
        rcases pPar with ⟨sPar, ePar, bPar⟩
        have hsPar_mem : sPar ∈ spec.allowedStar :=
          ih w.parent (by rw [RWord.parent_length, hlen]; simp) sPar ePar bPar hpar
        simp only [hpar] at h
        cases hlast : w.1.getLast? with
        | none => simp [hlast] at h
        | some c =>
          simp only [hlast] at h
          cases hs2 : sPar.2 c with
          | inl u => simp [hs2] at h
          | inr te =>
            rcases te with ⟨t', e'⟩
            simp only [hs2] at h
            split_ifs at h with hm hok
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact hok.1
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact (spec.extendOrFallback_spec hr hsPar_mem hs2).1
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact (spec.extendOrFallback_spec hr hsPar_mem hs2).1

theorem halfBuild_parent_compat (hr : HalfRoot spec) (a : ℕ → Move spec) {w : RWord spec.Col}
    (hne : w ≠ RWord.nil) {st : spec.StarData} {e : spec.E} {bit : Bool}
    (hw : halfBuild spec hr a w = some (st, e, bit)) :
    w.1.head? ≠ some hr.col ∧
    ∃ c sPar ePar bPar,
      w.1.getLast? = some c ∧
      halfBuild spec hr a w.parent = some (sPar, ePar, bPar) ∧
      sPar.2 c = Sum.inr (st.1, e) ∧
      st.2 c = Sum.inr (sPar.1, e) := by
  have hpos : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hne (Subtype.ext h))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [spec.halfBuild_step_eq hr a hn] at hw
  by_cases hh : w.1.head? = some hr.col
  · simp [hh] at hw
  · simp only [hh, ↓reduceIte] at hw
    cases hpar : halfBuild spec hr a w.parent with
    | none => simp [hpar] at hw
    | some pPar =>
      rcases pPar with ⟨sPar, ePar, bPar⟩
      have hsPar_mem : sPar ∈ spec.allowedStar :=
        spec.halfBuild_mem_allowed hr a w.parent.1.length w.parent rfl sPar ePar bPar hpar
      simp only [hpar] at hw
      cases hlast : w.1.getLast? with
      | none => simp [hlast] at hw
      | some c =>
        simp only [hlast] at hw
        cases hs2 : sPar.2 c with
        | inl u => simp [hs2] at hw
        | inr te =>
          rcases te with ⟨t', e'⟩
          simp only [hs2] at hw
          refine ⟨hh, c, sPar, ePar, bPar, rfl, rfl, ?_, ?_⟩
          · split_ifs at hw with hm hok
            · simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩; rw [hs2, hok.2.1]
            · simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩
              rw [hs2, (spec.extendOrFallback_spec hr hsPar_mem hs2).2.1]
            · simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩
              rw [hs2, (spec.extendOrFallback_spec hr hsPar_mem hs2).2.1]
          · split_ifs at hw with hm hok
            · simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩; exact hok.2.2
            · simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩
              exact (spec.extendOrFallback_spec hr hsPar_mem hs2).2.2
            · simp only [Option.some.injEq, Prod.mk.injEq] at hw
              rcases hw with ⟨rfl, rfl, rfl⟩
              exact (spec.extendOrFallback_spec hr hsPar_mem hs2).2.2

/-- Helper: when `w.neighbor c` grows by 1, its parent is `w` and its last element is `c`. -/
theorem neighbor_grow_info (w : RWord spec.Col) (c : spec.Col)
    (hgrow : (w.neighbor c).1.length = w.1.length + 1) :
    (w.neighbor c).parent = w ∧ (w.neighbor c).1.getLast? = some c ∧ w.neighbor c ≠ RWord.nil := by
  have hne_last : w.1.getLast? ≠ some c := by
    intro hl
    have hw_ne : w.1 ≠ [] := fun h0 => by rw [h0] at hl; simp at hl
    have hweq := List.dropLast_append_getLast hw_ne
    have hgl : w.1.getLast hw_ne = c := by
      rw [List.getLast?_eq_some_getLast hw_ne] at hl; exact Option.some.inj hl
    rw [hgl] at hweq
    have hrev : w.1.reverse = c :: w.1.dropLast.reverse := by
      conv_lhs => rw [← hweq]; simp
    have hlen : (w.neighbor c).1.length = w.1.dropLast.length := by
      simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList]
    have hlenw : w.1.length = w.1.dropLast.length + 1 := by
      conv_lhs => rw [← hweq]
      rw [List.length_append, List.length_singleton]
    omega
  have hnb : (w.neighbor c).1 = w.1 ++ [c] := by
    cases hrev : w.1.reverse with
    | nil =>
      have hw0 : w.1 = [] := List.reverse_eq_nil_iff.mp hrev
      simp [RWord.neighbor, RWord.neighborList, hw0, RWord.stepList]
    | cons b bs =>
      have hw_eq : w.1 = bs.reverse ++ [b] := by
        have := congrArg List.reverse hrev; simpa using this
      have hbc : c ≠ b := by
        intro heq; subst heq; apply hne_last
        rw [hw_eq]; simp
      simp [RWord.neighbor, RWord.neighborList, RWord.stepList, hbc, hw_eq]
  refine ⟨Subtype.ext (by simp [RWord.parent, hnb]), by simp [hnb],
    fun h => by rw [h] at hgrow; simp [RWord.nil] at hgrow⟩

theorem halfBuild_child_none (hr : HalfRoot spec) (a : ℕ → Move spec) {w : RWord spec.Col}
    {st : spec.StarData} {e : spec.E} {bit : Bool}
    (hw : halfBuild spec hr a w = some (st, e, bit)) {c : spec.Col}
    (hgrow : (w.neighbor c).1.length = w.1.length + 1)
    (hh : (w.neighbor c).1.head? ≠ some hr.col) (hnone : st.2 c = Sum.inl ()) :
    halfBuild spec hr a (w.neighbor c) = none := by
  obtain ⟨hpar, hlast, _⟩ := spec.neighbor_grow_info w c hgrow
  rw [spec.halfBuild_step_eq hr a hgrow]
  simp [hh, hpar, hw, hlast, hnone]

theorem halfBuild_child_some (hr : HalfRoot spec) (a : ℕ → Move spec) {w : RWord spec.Col}
    {st : spec.StarData} {e : spec.E} {bit : Bool}
    (hw : halfBuild spec hr a w = some (st, e, bit)) {c : spec.Col} {t' : spec.VType} {e' : spec.E}
    (hgrow : (w.neighbor c).1.length = w.1.length + 1)
    (hh : (w.neighbor c).1.head? ≠ some hr.col) (hsome : st.2 c = Sum.inr (t', e')) :
    ∃ st' bit', halfBuild spec hr a (w.neighbor c) = some (st', e', bit') ∧ st'.1 = t' := by
  obtain ⟨hpar, hlast, _⟩ := spec.neighbor_grow_info w c hgrow
  rw [spec.halfBuild_step_eq hr a hgrow]
  simp only [hh, ↓reduceIte, hpar, hw, hlast, hsome]
  have hst_mem : st ∈ spec.allowedStar := spec.halfBuild_mem_allowed hr a w.1.length w rfl st e bit hw
  split_ifs with hm hok
  · exact ⟨_, _, rfl, hok.2.1⟩
  · exact ⟨_, _, rfl, (spec.extendOrFallback_spec hr hst_mem hsome).2.1⟩
  · exact ⟨_, _, rfl, (spec.extendOrFallback_spec hr hst_mem hsome).2.1⟩


/-! ### Non-periodic bit strategy (gives `Lower 0` and `Upper k`) -/

/-- Canonical star-only outward half-tree from `hr` (used to build legal moves carrying `sqBit`). -/
def fixedHalfStar (hr : HalfRoot spec) :
    (n : ℕ) → (w : RWord spec.Col) → w.1.length = n → Option (spec.StarData × spec.E)
  | 0, _, _ => some (Classical.choose hr.hex, default)
  | n + 1, w, hlen =>
    if w.1.head? = some hr.col then none
    else
      have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hlen]; simp
      match fixedHalfStar hr n w.parent hparlen with
      | none => none
      | some (sPar, _) =>
        match w.1.getLast? with
        | none => none
        | some c =>
          match sPar.2 c with
          | Sum.inl () => none
          | Sum.inr (t', e') => some (spec.extendOrFallback hr sPar c t' e', e')

/-- Move sequence playing `fixedHalfStar hr` with free bit `sqBit r` at depth `r`. -/
def sqMoves (hr : HalfRoot spec) : ℕ → Move spec :=
  fun r => ⟨r, fun w =>
    match spec.fixedHalfStar hr w.1.1.length w.1 rfl with
    | some (st, _) => (st, sqBit r)
    | none => (Classical.choose hr.hex, sqBit r)⟩

private theorem fixedHalfStar_mem (hr : HalfRoot spec) :
    ∀ (n : ℕ) (w : RWord spec.Col) (hlen : w.1.length = n) st e,
      spec.fixedHalfStar hr n w hlen = some (st, e) → st ∈ spec.allowedStar
  | 0, _, _, st, e, h => by
    simp only [fixedHalfStar, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact (Classical.choose_spec hr.hex).1
  | n + 1, w, hlen, st, e, h => by
    simp only [fixedHalfStar] at h
    by_cases hh : w.1.head? = some hr.col
    · simp [hh] at h
    · simp only [hh, ↓reduceIte] at h
      have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hlen]; simp
      cases hpar : spec.fixedHalfStar hr n w.parent hparlen with
      | none => simp [hpar] at h
      | some pPar =>
        rcases pPar with ⟨sPar, ePar⟩
        have hsPar_mem := fixedHalfStar_mem hr n w.parent hparlen sPar ePar hpar
        simp only [hpar] at h
        cases hlast : w.1.getLast? with
        | none => simp [hlast] at h
        | some c =>
          simp only [hlast] at h
          cases hs : sPar.2 c with
          | inl _ => simp [hs] at h
          | inr te =>
            rcases te with ⟨t', e'⟩
            simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]
            exact (spec.extendOrFallback_spec hr hsPar_mem hs).1

private theorem fixedHalfStar_cast (hr : HalfRoot spec) {n₁ n₂ : ℕ} (heq : n₁ = n₂)
    (w : RWord spec.Col) (h1 : w.1.length = n₁) (h2 : w.1.length = n₂) :
    spec.fixedHalfStar hr n₁ w h1 = spec.fixedHalfStar hr n₂ w h2 := by
  subst heq; rfl

theorem halfBuild_sqMoves (hr : HalfRoot spec) :
    ∀ (n : ℕ) (w : RWord spec.Col) (hlen : w.1.length = n),
      halfBuild spec hr (spec.sqMoves hr) w =
        (spec.fixedHalfStar hr n w hlen).map (fun p => (p.1, p.2, sqBit n)) := by
  intro n
  induction n with
  | zero =>
    intro w hlen
    have hw0 : w = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    subst hw0
    change halfBuildPref spec hr 0 (fun j => spec.sqMoves hr j.1) RWord.nil rfl = _
    have hc := Classical.choose_spec hr.hex
    have h0 : spec.fixedHalfStar hr (RWord.nil : RWord spec.Col).1.length RWord.nil rfl =
        some (Classical.choose hr.hex, default) := rfl
    simp only [halfBuildPref, sqMoves, h0, fixedHalfStar, ↓reduceDIte, hc.1, hc.2.1, hc.2.2,
      and_self, ↓reduceIte, Option.map_some]
  | succ n ih =>
    intro w hlen
    rw [spec.halfBuild_step_eq hr (spec.sqMoves hr) hlen]
    by_cases hh : w.1.head? = some hr.col
    · simp [hh, fixedHalfStar]
    · simp only [hh, ↓reduceIte, fixedHalfStar]
      have hparlen : w.parent.1.length = n := by rw [RWord.parent_length, hlen]; simp
      rw [ih w.parent hparlen]
      cases hpar : spec.fixedHalfStar hr n w.parent hparlen with
      | none => simp
      | some pPar =>
        rcases pPar with ⟨sPar, ePar⟩
        have hsPar_mem := spec.fixedHalfStar_mem hr n w.parent hparlen sPar ePar hpar
        simp only [Option.map_some]
        cases hlast : w.1.getLast? with
        | none => simp
        | some c =>
          simp only []
          cases hs : sPar.2 c with
          | inl _ => simp
          | inr te =>
            rcases te with ⟨t', e'⟩
            have hstar_eq : spec.fixedHalfStar hr w.1.length w rfl =
                some (spec.extendOrFallback hr sPar c t' e', e') := by
              rw [spec.fixedHalfStar_cast hr hlen w rfl hlen]
              simp [fixedHalfStar, hh, hpar, hlast, hs]
            have hspec := spec.extendOrFallback_spec hr hsPar_mem hs
            simp [sqMoves, hstar_eq, hspec.1, hspec.2.1, hspec.2.2]

theorem halfBuild_sqMoves_bit (hr : HalfRoot spec) (w : RWord spec.Col) {st : spec.StarData}
    {e : spec.E} {bit : Bool}
    (hw : halfBuild spec hr (spec.sqMoves hr) w = some (st, e, bit)) :
    bit = sqBit w.1.length := by
  rw [spec.halfBuild_sqMoves hr w.1.length w rfl] at hw
  cases hf : spec.fixedHalfStar hr w.1.length w rfl with
  | none => simp [hf] at hw
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    exact hw.2.2.symm


end HalfProps
end TreeSpec
end Paper3
