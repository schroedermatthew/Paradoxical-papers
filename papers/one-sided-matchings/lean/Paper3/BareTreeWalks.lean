import Paper3.TreeSpace

/-!
# Paper 3, Appendix A.1–A.2: Rigid trees, nonrigid choice (Lemma A.1), and Borel distance marks (Lemma A.2)

For any `spec : TreeSpec d` with finite discrete edge marks `spec.E`:
- `bareWalkEnd`: iterated rerooting on `BareTree spec` (`𝒯`), with `bareWalkEnd_reverse_invol`,
  `bareWalkEnd_step`, `bareWalkEnd_present_coords`, `reduceList`, and `wordBetween`.
- `IsRigid`: distinct present vertices have distinct rooted types; invariant under rerooting,
  and `{t | IsRigid t}` is Borel (`measurableSet_isRigid`).
- **`lemmaA2_mark_rigid`** (Lemma A.2): Borel map `ι : BareTree spec → FullTree spec`
  commuting with rerooting on rigid trees with `forget (ι t) = t`.
- **`lemmaA1_nonrigid_choice`** (Lemma A.1): Borel map `a : BareTree spec → spec.Col` choosing
  an active color at every nonrigid `t` with `a (bareTurn (a t) t) ≠ a t` and eventually
  periodic forward orbit (hence a non-backtracking ray in `t` with eventually periodic free bits,
  `nonrigid_ray_eventually_periodic`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

/-! ### Basic rerooting algebra on `BareTree spec` -/

theorem bareTurn_val_of_active (c : spec.Col) {x : BareTree spec}
    (hx : (x.1 (RWord.single c)).1 = true) :
    (spec.bareTurn c x).1 = spec.bareRerootRaw c x.1 := by
  change (if h : (x.1 (RWord.single c)).1 = true then
      (⟨spec.bareRerootRaw c x.1, spec.isBareValid_reroot c x.2 h⟩ : BareTree spec)
    else x).1 = _
  simp [hx]

theorem bareTurn_of_not_active (c : spec.Col) {x : BareTree spec}
    (hx : (x.1 (RWord.single c)).1 ≠ true) :
    spec.bareTurn c x = x := by
  apply Subtype.ext
  change (if h : (x.1 (RWord.single c)).1 = true then
      (⟨spec.bareRerootRaw c x.1, spec.isBareValid_reroot c x.2 h⟩ : BareTree spec)
    else x).1 = x.1
  simp [hx]

theorem bareTurn_invol (c : spec.Col) (x : BareTree spec) :
    spec.bareTurn c (spec.bareTurn c x) = x :=
  (spec.bareTurn c).left_inv x

theorem bareTurn_stays (c : spec.Col) {x : BareTree spec}
    (hx : (x.1 (RWord.single c)).1 = true) :
    ((spec.bareTurn c x).1 (RWord.single c)).1 = true := by
  rw [spec.bareTurn_val_of_active c hx]
  simp [bareRerootRaw, x.2.1]

theorem bareTurn_changes_side (c : spec.Col) {x : BareTree spec}
    (hx : (x.1 (RWord.single c)).1 = true) :
    spec.side ((spec.bareTurn c x).1 RWord.nil).2.1 = !spec.side (x.1 RWord.nil).2.1 := by
  have hstar := x.2.2.2.2.2 RWord.nil x.2.1
  have hmem : (spec.bareStarAt x.1 RWord.nil).2 c =
      Sum.inr ((x.1 (RWord.single c)).2.1, (x.1 (RWord.single c)).2.2.1) := by
    simp only [bareStarAt, RWord.neighbor_nil, hx, ↓reduceIte]
    have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
      unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
    rw [hew]
  have hbip := spec.star_bipartite _ hstar c _ _ hmem
  rw [spec.bareTurn_val_of_active c hx]
  simpa [bareStarAt, bareRerootRaw] using hbip

theorem bareTurn_ne_self (c : spec.Col) {x : BareTree spec}
    (hx : (x.1 (RWord.single c)).1 = true) :
    spec.bareTurn c x ≠ x := by
  intro heq
  have hside := congrArg (fun z : BareTree spec => spec.side (z.1 RWord.nil).2.1) heq
  rw [spec.bareTurn_changes_side c hx] at hside
  cases hb : spec.side (x.1 RWord.nil).2.1 <;> simp [hb] at hside

/-- Iterated rerooting along a list of colors on `BareTree spec`. -/
def bareWalkEnd (spec : TreeSpec d) : List spec.Col → BareTree spec → BareTree spec
  | [], x => x
  | c :: rest, x => bareWalkEnd spec rest (spec.bareTurn c x)

theorem bareWalkEnd_append (l₁ l₂ : List spec.Col) (x : BareTree spec) :
    bareWalkEnd spec (l₁ ++ l₂) x = bareWalkEnd spec l₂ (bareWalkEnd spec l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons c rest ih => simp only [List.cons_append, bareWalkEnd, ih]

theorem bareWalkEnd_reverse_invol (l : List spec.Col) (x : BareTree spec) :
    bareWalkEnd spec l.reverse (bareWalkEnd spec l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.reverse_cons, bareWalkEnd, spec.bareWalkEnd_append, ih, spec.bareTurn_invol]

theorem continuous_bareWalkEnd (l : List spec.Col) : Continuous (bareWalkEnd spec l) := by
  induction l with
  | nil => exact continuous_id
  | cons c rest ih => exact ih.comp (spec.bareTurn c).continuous

/-- Left-stepping a reduced word corresponds unconditionally to first rerooting across `c`. -/
theorem bareWalkEnd_step (c : spec.Col) (w : RWord spec.Col) (x : BareTree spec) :
    bareWalkEnd spec (w.step c).1 x = bareWalkEnd spec w.1 (spec.bareTurn c x) := by
  cases hw : w.1 with
  | nil => simp [RWord.step, hw, RWord.stepList, bareWalkEnd]
  | cons a rest =>
    by_cases hca : c = a
    · subst a
      simp [RWord.step, hw, RWord.stepList, bareWalkEnd, spec.bareTurn_invol]
    · simp [RWord.step, hw, RWord.stepList, hca, bareWalkEnd]

/-- Reduce an arbitrary list of colors to a reduced word by folding `RWord.step`. -/
def reduceList {Col : Type*} [DecidableEq Col] (l : List Col) : RWord Col :=
  l.foldr RWord.step RWord.nil

theorem reduceList_length_le {Col : Type*} [DecidableEq Col] (l : List Col) :
    (reduceList l).1.length ≤ l.length := by
  induction l with
  | nil => simp [reduceList, RWord.nil]
  | cons c rest ih =>
    simp only [reduceList, List.foldr_cons, List.length_cons] at ih ⊢
    cases h : (rest.foldr RWord.step RWord.nil).1 with
    | nil => simp [RWord.step, h, RWord.stepList]
    | cons a bs =>
      simp only [RWord.step, h, RWord.stepList]
      split_ifs <;> simp_all; omega

theorem bareWalkEnd_foldr_step (l : List spec.Col) (v : RWord spec.Col) (x : BareTree spec) :
    bareWalkEnd spec (l.foldr RWord.step v).1 x = bareWalkEnd spec v.1 (bareWalkEnd spec l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldr_cons, bareWalkEnd, spec.bareWalkEnd_step, ih]

theorem bareWalkEnd_reduceList (l : List spec.Col) (x : BareTree spec) :
    bareWalkEnd spec (reduceList l).1 x = bareWalkEnd spec l x := by
  simpa [reduceList, bareWalkEnd, RWord.nil] using spec.bareWalkEnd_foldr_step l RWord.nil x

/-- Reduced word from `u` to `v` in the Cayley tree. -/
def wordBetween {Col : Type*} [DecidableEq Col] (u v : RWord Col) : RWord Col :=
  u.1.reverse.foldr RWord.step v

theorem foldr_step_reverse_cancel {Col : Type*} [DecidableEq Col] (l : List Col) (v : RWord Col) :
    l.foldr RWord.step (l.reverse.foldr RWord.step v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, ih,
      RWord.step_invol]

theorem wordBetween_length {Col : Type*} [DecidableEq Col] (u v : RWord Col) :
    (wordBetween u v).1.length = RWord.dist u v := by
  suffices ∀ n (u v : RWord Col), u.1.length = n → (wordBetween u v).1.length = RWord.dist u v from
    this u.1.length u v rfl
  intro n
  induction n with
  | zero =>
    intro u v hlen
    have hu0 : u = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    subst hu0
    simpa [wordBetween, RWord.nil] using (RWord.dist_nil v).symm
  | succ n ih =>
    intro u v hlen
    rcases u with ⟨ul, huch⟩
    cases ul with
    | nil => simp at hlen
    | cons c rest =>
      let u' : RWord Col := ⟨rest, huch.tail⟩
      have hu'_step : u'.step c = ⟨c :: rest, huch⟩ := by
        apply Subtype.ext
        cases rest with
        | nil => simp [RWord.step, RWord.stepList, u']
        | cons b bs =>
          have hne : c ≠ b := (List.isChain_cons_cons.mp huch).1
          simp [RWord.step, RWord.stepList, u', hne]
      have hwb : wordBetween ⟨c :: rest, huch⟩ v = wordBetween u' (v.step c) := by
        simp [wordBetween, u', List.reverse_cons, List.foldr_append]
      rw [hwb, ih u' (v.step c) (by simp [u']; simp at hlen; exact hlen)]
      rw [← RWord.dist_step c u' (v.step c), hu'_step, RWord.step_invol]

theorem bareWalkEnd_wordBetween (u v : RWord spec.Col) (t : BareTree spec) :
    bareWalkEnd spec (wordBetween u v).1 (bareWalkEnd spec u.1 t) = bareWalkEnd spec v.1 t := by
  rw [wordBetween, spec.bareWalkEnd_foldr_step, spec.bareWalkEnd_reverse_invol]

/-- Prefix closure along present words in `BareTree spec`. -/
theorem bare_present_of_prefix (x : BareTree spec) {w₁ w₂ : RWord spec.Col}
    (hp : w₁.1 <+: w₂.1) (hw₂ : (x.1 w₂).1 = true) : (x.1 w₁).1 = true := by
  suffices ∀ n (w₂ : RWord spec.Col), w₂.1.length - w₁.1.length = n →
      w₁.1 <+: w₂.1 → (x.1 w₂).1 = true → (x.1 w₁).1 = true from
    this (w₂.1.length - w₁.1.length) w₂ rfl hp hw₂
  intro n
  induction n with
  | zero =>
    intro w₂ hdiff hp hw₂
    obtain ⟨t, ht⟩ := hp
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ht; simp at this; omega)
    subst ht0; simp at ht
    rwa [Subtype.ext ht]
  | succ k ih =>
    intro w₂ hdiff hp hw₂
    have hne2 : w₂ ≠ RWord.nil := by
      intro h; rw [h] at hdiff; simp [RWord.nil] at hdiff
    obtain ⟨t, ht⟩ := hp
    have htne : t ≠ [] := by
      intro h; subst h; simp at ht; rw [← ht] at hdiff; omega
    have hp' : w₁.1 <+: w₂.parent.1 := by
      refine ⟨t.dropLast, ?_⟩
      simp only [RWord.parent, ← ht]
      exact (List.dropLast_append_of_ne_nil htne).symm
    have hdiff' : w₂.parent.1.length - w₁.1.length = k := by
      rw [RWord.parent_length]; have := congrArg List.length ht; simp at this; omega
    exact ih w₂.parent hdiff' hp' (x.2.2.2.1 w₂ hne2 hw₂)

/-- Walking along any present reduced word `w` in `x : BareTree spec` uses only active steps
and shifts coordinates via `w.1.foldr RWord.step`. -/
theorem bareWalkEnd_present_coords (x : BareTree spec) (w : RWord spec.Col)
    (hw : (x.1 w).1 = true) :
    (∀ (k : ℕ) (hk : k < w.1.length),
      ((bareWalkEnd spec (w.1.take k) x).1 (RWord.single w.1[k])).1 = true) ∧
    ∀ u : RWord spec.Col,
      ((bareWalkEnd spec w.1 x).1 u).1 = (x.1 (w.1.foldr RWord.step u)).1 ∧
      ((bareWalkEnd spec w.1 x).1 u).2.1 = (x.1 (w.1.foldr RWord.step u)).2.1 ∧
      ((bareWalkEnd spec w.1 x).1 u).2.2.2 = (x.1 (w.1.foldr RWord.step u)).2.2.2 := by
  suffices ∀ n (x : BareTree spec) (w : RWord spec.Col), w.1.length = n → (x.1 w).1 = true →
      (∀ (k : ℕ) (hk : k < w.1.length),
        ((bareWalkEnd spec (w.1.take k) x).1 (RWord.single w.1[k])).1 = true) ∧
      ∀ u : RWord spec.Col,
        ((bareWalkEnd spec w.1 x).1 u).1 = (x.1 (w.1.foldr RWord.step u)).1 ∧
        ((bareWalkEnd spec w.1 x).1 u).2.1 = (x.1 (w.1.foldr RWord.step u)).2.1 ∧
        ((bareWalkEnd spec w.1 x).1 u).2.2.2 = (x.1 (w.1.foldr RWord.step u)).2.2.2 from
    this w.1.length x w rfl hw
  intro n
  induction n with
  | zero =>
    intro x w hlen _
    have hw0 : w = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    subst hw0
    exact ⟨fun k hk => (Nat.not_lt_zero k hk).elim, fun u => ⟨rfl, rfl, rfl⟩⟩
  | succ n ih =>
    intro x w hlen hw
    rcases w with ⟨wl, hwch⟩
    cases wl with
    | nil => simp at hlen
    | cons c rest =>
      have hc_pref : (RWord.single c).1 <+: (⟨c :: rest, hwch⟩ : RWord spec.Col).1 :=
        ⟨rest, by simp [RWord.single]⟩
      have hc_act : (x.1 (RWord.single c)).1 = true := spec.bare_present_of_prefix x hc_pref hw
      let w' : RWord spec.Col := ⟨rest, hwch.tail⟩
      have hw'_step : w'.step c = ⟨c :: rest, hwch⟩ := by
        apply Subtype.ext
        cases rest with
        | nil => simp [RWord.step, RWord.stepList, w']
        | cons b bs =>
          have hne : c ≠ b := (List.isChain_cons_cons.mp hwch).1
          simp [RWord.step, RWord.stepList, w', hne]
      have hw'_pres : ((spec.bareTurn c x).1 w').1 = true := by
        rw [spec.bareTurn_val_of_active c hc_act]
        simpa [bareRerootRaw, hw'_step] using hw
      have hw'_len : w'.1.length = n := by simp [w']; simp at hlen; exact hlen
      obtain ⟨hact', hcoords'⟩ := ih (spec.bareTurn c x) w' hw'_len hw'_pres
      refine ⟨fun k hk => ?_, fun u => ?_⟩
      · cases k with
        | zero => simpa [bareWalkEnd] using hc_act
        | succ k =>
          have hk' : k < w'.1.length := by simp [w']; simp at hk; omega
          simpa [bareWalkEnd, w'] using hact' k hk'
      · change ((bareWalkEnd spec w'.1 (spec.bareTurn c x)).1 u).1 = _ ∧
            ((bareWalkEnd spec w'.1 (spec.bareTurn c x)).1 u).2.1 = _ ∧
            ((bareWalkEnd spec w'.1 (spec.bareTurn c x)).1 u).2.2.2 = _
        have h1 := hcoords' u
        have hturn : ∀ v : RWord spec.Col,
            ((spec.bareTurn c x).1 v).1 = (x.1 (v.step c)).1 ∧
            ((spec.bareTurn c x).1 v).2.1 = (x.1 (v.step c)).2.1 ∧
            ((spec.bareTurn c x).1 v).2.2.2 = (x.1 (v.step c)).2.2.2 := fun v => by
          rw [spec.bareTurn_val_of_active c hc_act]
          simp [bareRerootRaw]
        have h2 := hturn (w'.1.foldr RWord.step u)
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- Walking along a list `l` of active steps with `l.IsChain (· ≠ ·)` lands at a present word `⟨l, hl⟩`. -/
theorem present_of_active_chain (x : BareTree spec) (l : List spec.Col) (hl : l.IsChain (· ≠ ·))
    (hact : ∀ (k : ℕ) (hk : k < l.length),
      ((bareWalkEnd spec (l.take k) x).1 (RWord.single l[k])).1 = true) :
    (x.1 ⟨l, hl⟩).1 = true := by
  induction l generalizing x with
  | nil => exact x.2.1
  | cons c rest ih =>
    have hc : (x.1 (RWord.single c)).1 = true := by
      have h0 := hact 0 (by simp)
      simpa [bareWalkEnd] using h0
    have hrest : rest.IsChain (· ≠ ·) := hl.tail
    have hact' : ∀ (k : ℕ) (hk : k < rest.length),
        ((bareWalkEnd spec (rest.take k) (spec.bareTurn c x)).1 (RWord.single rest[k])).1 = true := by
      intro k hk
      have := hact (k + 1) (by simp; omega)
      simpa [bareWalkEnd] using this
    have hp := ih (spec.bareTurn c x) hrest hact'
    rw [spec.bareTurn_val_of_active c hc] at hp
    simp only [bareRerootRaw] at hp
    have hstep : RWord.step c ⟨rest, hrest⟩ = ⟨c :: rest, hl⟩ := by
      apply Subtype.ext
      cases rest with
      | nil => simp [RWord.step, RWord.stepList]
      | cons b bs =>
        have hne : c ≠ b := (List.isChain_cons_cons.mp hl).1
        simp [RWord.step, RWord.stepList, hne]
    rwa [hstep] at hp

/-! ### Reachability and Rigid trees `P` (Appendix A.1) -/

/-- Two bare trees lie in the same rerooting component (`Reachable`). -/
def Reachable (t x : BareTree spec) : Prop :=
  ∃ w : RWord spec.Col, (t.1 w).1 = true ∧ bareWalkEnd spec w.1 t = x

theorem reachable_refl (t : BareTree spec) : spec.Reachable t t :=
  ⟨RWord.nil, t.2.1, rfl⟩

theorem reachable_symm {t x : BareTree spec} (h : spec.Reachable t x) : spec.Reachable x t := by
  obtain ⟨w, hw, rfl⟩ := h
  let wRev : RWord spec.Col := ⟨w.1.reverse, RWord.reverse_isChain w.2⟩
  refine ⟨wRev, ?_, spec.bareWalkEnd_reverse_invol w.1 t⟩
  have hc := (spec.bareWalkEnd_present_coords t w hw).2 wRev
  rw [hc.1]
  have hnil : w.1.foldr RWord.step wRev = RWord.nil := by
    have h1 := foldr_step_reverse_cancel w.1 RWord.nil
    have h2 : w.1.reverse.foldr RWord.step RWord.nil = wRev := spec.foldr_step_nil wRev.1 wRev.2
    rwa [h2] at h1
  rw [hnil]; exact t.2.1

theorem reachable_trans {t x y : BareTree spec} (h1 : spec.Reachable t x) (h2 : spec.Reachable x y) :
    spec.Reachable t y := by
  obtain ⟨u, hu, rfl⟩ := h1
  obtain ⟨v, hv, rfl⟩ := h2
  refine ⟨u.1.foldr RWord.step v, ?_, spec.bareWalkEnd_foldr_step u.1 v t⟩
  rw [← ((spec.bareWalkEnd_present_coords t u hu).2 v).1]
  exact hv

/-- **Appendix A.1**: A bare tree `t : BareTree spec` is rigid if distinct present vertices
have distinct rooted types. -/
def IsRigid (t : BareTree spec) : Prop :=
  ∀ u v : RWord spec.Col, (t.1 u).1 = true → (t.1 v).1 = true →
    bareWalkEnd spec u.1 t = bareWalkEnd spec v.1 t → u = v

theorem isRigid_bareTurn (c : spec.Col) {t : BareTree spec}
    (hc : (t.1 (RWord.single c)).1 = true) :
    spec.IsRigid (spec.bareTurn c t) ↔ spec.IsRigid t := by
  have himp : ∀ x : BareTree spec, (x.1 (RWord.single c)).1 = true →
      spec.IsRigid x → spec.IsRigid (spec.bareTurn c x) := by
    intro x hxc hrig u v hu hv heq
    rw [spec.bareTurn_val_of_active c hxc] at hu hv
    simp only [bareRerootRaw] at hu hv
    rw [← spec.bareWalkEnd_step c u x, ← spec.bareWalkEnd_step c v x] at heq
    exact RWord.step_injective c (hrig (u.step c) (v.step c) hu hv heq)
  refine ⟨fun h => ?_, himp t hc⟩
  have h1 := himp (spec.bareTurn c t) (spec.bareTurn_stays c hc) h
  rwa [spec.bareTurn_invol] at h1

theorem isRigid_bareWalkEnd_present {t : BareTree spec} {w : RWord spec.Col}
    (hw : (t.1 w).1 = true) :
    spec.IsRigid (bareWalkEnd spec w.1 t) ↔ spec.IsRigid t := by
  suffices ∀ n (t : BareTree spec) (w : RWord spec.Col), w.1.length = n → (t.1 w).1 = true →
      (spec.IsRigid (bareWalkEnd spec w.1 t) ↔ spec.IsRigid t) from
    this w.1.length t w rfl hw
  intro n
  induction n with
  | zero =>
    intro t w hlen _
    have hw0 : w = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    subst hw0; rfl
  | succ n ih =>
    intro t w hlen hw
    rcases w with ⟨wl, hwch⟩
    cases wl with
    | nil => simp at hlen
    | cons c rest =>
      have hc_pref : (RWord.single c).1 <+: (⟨c :: rest, hwch⟩ : RWord spec.Col).1 :=
        ⟨rest, by simp [RWord.single]⟩
      have hc_act : (t.1 (RWord.single c)).1 = true := spec.bare_present_of_prefix t hc_pref hw
      let w' : RWord spec.Col := ⟨rest, hwch.tail⟩
      have hw'_step : w'.step c = ⟨c :: rest, hwch⟩ := by
        apply Subtype.ext
        cases rest with
        | nil => simp [RWord.step, RWord.stepList, w']
        | cons b bs =>
          have hne : c ≠ b := (List.isChain_cons_cons.mp hwch).1
          simp [RWord.step, RWord.stepList, w', hne]
      have hw'_pres : ((spec.bareTurn c t).1 w').1 = true := by
        rw [spec.bareTurn_val_of_active c hc_act]
        simpa [bareRerootRaw, hw'_step] using hw
      change spec.IsRigid (bareWalkEnd spec w'.1 (spec.bareTurn c t)) ↔ spec.IsRigid t
      rw [ih (spec.bareTurn c t) w' (by simp [w']; simp at hlen; exact hlen) hw'_pres,
        spec.isRigid_bareTurn c hc_act]

theorem measurableSet_isRigid [MeasurableSpace (BareTree spec)] [BorelSpace (BareTree spec)] :
    MeasurableSet {t : BareTree spec | spec.IsRigid t} := by
  have hcompl : {t : BareTree spec | spec.IsRigid t}ᶜ =
      ⋃ (u : RWord spec.Col) (v : RWord spec.Col) (_ : u ≠ v),
        {t | (t.1 u).1 = true} ∩ {t | (t.1 v).1 = true} ∩
          {t | bareWalkEnd spec u.1 t = bareWalkEnd spec v.1 t} := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, IsRigid, Set.mem_iUnion, Set.mem_inter_iff]
    push Not
    constructor
    · rintro ⟨u, v, hu, hv, heq, hne⟩; exact ⟨u, v, hne, ⟨hu, hv⟩, heq⟩
    · rintro ⟨u, v, hne, ⟨hu, hv⟩, heq⟩; exact ⟨u, v, hu, hv, heq, hne⟩
  rw [← MeasurableSet.compl_iff, hcompl]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => ?_
  have hc_pres (w : RWord spec.Col) : Continuous (fun t : BareTree spec => (t.1 w).1) :=
    continuous_fst.comp ((continuous_apply w).comp continuous_subtypeVal)
  exact ((isClosed_eq (hc_pres u) continuous_const).measurableSet.inter
    (isClosed_eq (hc_pres v) continuous_const).measurableSet).inter
    (isClosed_eq (spec.continuous_bareWalkEnd u.1) (spec.continuous_bareWalkEnd v.1)).measurableSet

/-! ### Ball codes (for any `spec : TreeSpec d`) -/

/-- Radius-`n` ball data of a bare tree. -/
abbrev BallType (n : ℕ) :=
  (w : RWord.ballFinset (Col := spec.Col) n) → Bool × spec.VType × spec.E × Bool

/-- Read the radius-`n` ball of `t : BareTree spec`. -/
def ballCode (n : ℕ) (t : BareTree spec) : spec.BallType n :=
  fun w => t.1 w.1

theorem eq_of_ballCode_eq {t₁ t₂ : BareTree spec}
    (h : ∀ n, spec.ballCode n t₁ = spec.ballCode n t₂) : t₁ = t₂ := by
  apply Subtype.ext
  funext w
  exact congrFun (h w.1.length) ⟨w, RWord.mem_ballFinset le_rfl⟩

theorem exists_ballCode_ne {t₁ t₂ : BareTree spec} (hne : t₁ ≠ t₂) :
    ∃ n, spec.ballCode n t₁ ≠ spec.ballCode n t₂ := by
  by_contra hall
  push Not at hall
  exact hne (spec.eq_of_ballCode_eq hall)

/-- Every `w ∈ RWord.ballFinset n` has `w.1.length ≤ n`. -/
theorem length_le_of_mem_ballFinset {n : ℕ} {w : RWord spec.Col}
    (hw : w ∈ RWord.ballFinset (Col := spec.Col) n) : w.1.length ≤ n := by
  have hlen : ∀ (m : ℕ) (l : List spec.Col), l ∈ RWord.listsUpTo m → l.length ≤ m := by
    intro m
    induction m with
    | zero => intro l hl; simp [RWord.listsUpTo] at hl; subst hl; simp
    | succ m ihm =>
      intro l hl
      simp only [RWord.listsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and] at hl
      rcases hl with hl | ⟨l', hl', c, rfl⟩
      · exact Nat.le_succ_of_le (ihm l hl)
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ihm l' hl')
  simp only [RWord.ballFinset, Finset.mem_filterMap] at hw
  obtain ⟨p, _, hp⟩ := hw
  by_cases hch : p.1.IsChain (· ≠ ·)
  · simp only [hch, ↓reduceDIte, Option.some.injEq] at hp
    rw [← hp]; exact hlen n p.1 p.2
  · simp [hch] at hp

theorem ballCode_mono {k n : ℕ} (hkn : k ≤ n) {t₁ t₂ : BareTree spec}
    (h : spec.ballCode n t₁ = spec.ballCode n t₂) : spec.ballCode k t₁ = spec.ballCode k t₂ := by
  funext w
  have hwle : w.1.1.length ≤ n := le_trans (spec.length_le_of_mem_ballFinset w.2) hkn
  exact congrFun h ⟨w.1, RWord.mem_ballFinset hwle⟩

/-! ### Finite-ball coding and Appendix A.1–A.2 when `spec.E` is finite and discrete -/

section FiniteEdge

variable [Fintype spec.E] [DiscreteTopology spec.E]

omit [Fintype spec.E] in
theorem isLocallyConstant_ballCode (n : ℕ) : IsLocallyConstant (spec.ballCode n) := by
  have hc : Continuous (spec.ballCode n) :=
    continuous_pi fun w => (continuous_apply w.1).comp continuous_subtypeVal
  exact (IsLocallyConstant.iff_continuous _).mpr hc


end FiniteEdge
end TreeSpec
end Paper3
