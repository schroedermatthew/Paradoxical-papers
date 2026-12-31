import Paper1.Borel

/-!
# Paper 1: the presentation by Borel involutions, proved for locally finite Borel graphs

Section 7.1 quotes [KST99, Proposition 4.10] for the presentation. Here it is proved for locally
finite Borel graphs, which is the case that Theorem B uses. The steps are Novikov's separation
theorem, the finite case of the Lusin–Novikov uniformization theorem, and the argument of Feldman
and Moore.
-/

namespace Paper1

open Topology MeasureTheory

/-! ### Novikov's separation theorem -/

section Novikov

variable {α : Type*}

/-- Borel sets that contain the sets `S n` have empty intersection. -/
def BorelSeparated [MeasurableSpace α] (S : ℕ → Set α) : Prop :=
  ∃ B : ℕ → Set α, (∀ n, MeasurableSet (B n)) ∧ (∀ n, S n ⊆ B n) ∧ ⋂ n, B n = ∅

/-- One of the sets may be split into countably many parts. -/
theorem BorelSeparated.of_split [MeasurableSpace α] {S : ℕ → Set α} {S' : ℕ → ℕ → Set α} (k : ℕ)
    (hk : S k ⊆ ⋃ m, S' m k) (hne : ∀ m n, n ≠ k → S n ⊆ S' m n)
    (h : ∀ m, BorelSeparated (S' m)) : BorelSeparated S := by
  classical
  choose B hBm hSB hB using h
  refine ⟨fun n => if n = k then ⋃ m, B m k else ⋂ m, B m n, fun n => ?_, fun n => ?_, ?_⟩
  · by_cases hn : n = k
    · simp only [hn, if_true]
      exact MeasurableSet.iUnion fun m => hBm m k
    · simp only [hn, if_false]
      exact MeasurableSet.iInter fun m => hBm m n
  · by_cases hn : n = k
    · subst hn
      simp only [if_true]
      exact hk.trans (Set.iUnion_mono fun m => hSB m n)
    · simp only [hn, if_false]
      exact Set.subset_iInter fun m => (hne m n hn).trans (hSB m n)
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [Set.mem_iInter] at hx
    have h1 := hx k
    simp only [if_true] at h1
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
    have h2 : x ∈ ⋂ n, B m n := by
      refine Set.mem_iInter.2 fun n => ?_
      by_cases hn : n = k
      · rw [hn]
        exact hm
      · have h3 := hx n
        simp only [hn, if_false] at h3
        exact Set.mem_iInter.1 h3 m
    rw [hB m] at h2
    exact h2

/-- The hard part of Novikov's theorem: if continuous images of the Baire space have empty
intersection, then they are separated by Borel sets. As in Lusin's theorem, a counterexample can be
narrowed down one coordinate at a time to a single point of each set. -/
theorem borelSeparated_range [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {f : ℕ → (ℕ → ℕ) → α} (hf : ∀ n, Continuous (f n))
    (h : ⋂ n, Set.range (f n) = ∅) : BorelSeparated fun n => Set.range (f n) := by
  classical
  by_contra hcon
  -- `y` codes a sequence of points of the Baire space; `C y t n` is what its first `t` values say
  -- about the point number `n`
  let C : (ℕ → ℕ) → ℕ → ℕ → Set (ℕ → ℕ) := fun y t n =>
    {z | ∀ i, Nat.pair n i < t → z i = y (Nat.pair n i)}
  have hstep : ∀ t (y : ℕ → ℕ), ∃ m, (¬BorelSeparated fun n => f n '' C y t n) →
      ¬BorelSeparated fun n => f n '' C (Function.update y t m) (t + 1) n := by
    intro t y
    by_contra hall
    have hall' : ∀ m, (¬BorelSeparated fun n => f n '' C y t n) ∧
        BorelSeparated fun n => f n '' C (Function.update y t m) (t + 1) n := by
      intro m
      by_contra h1
      exact hall ⟨m, fun h2 h3 => h1 ⟨h2, h3⟩⟩
    refine (hall' 0).1 (BorelSeparated.of_split t.unpair.1 ?_ ?_ fun m => (hall' m).2)
    · rintro _ ⟨z, hz, rfl⟩
      refine Set.mem_iUnion.2 ⟨z t.unpair.2, z, fun i hi => ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · rw [Function.update_of_ne h1.ne]
        exact hz i h1
      · have h2 : i = t.unpair.2 := by rw [← h1, Nat.unpair_pair]
        rw [h1, Function.update_self, ← h2]
    · rintro m n hn _ ⟨z, hz, rfl⟩
      refine ⟨z, fun i hi => ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · rw [Function.update_of_ne h1.ne]
        exact hz i h1
      · exact absurd (by rw [← h1, Nat.unpair_pair]) hn
  choose m hm using hstep
  let Y : ℕ → ℕ → ℕ := fun t =>
    Nat.rec (fun _ => 0) (fun t y => Function.update y t (m t y)) t
  have hYs : ∀ t, Y (t + 1) = Function.update (Y t) t (m t (Y t)) := fun _ => rfl
  have hY : ∀ t, ¬BorelSeparated fun n => f n '' C (Y t) t n := by
    intro t
    induction t with
    | zero =>
      have e : (fun n => f n '' C (Y 0) 0 n) = fun n => Set.range (f n) := by
        funext n
        have e' : C (Y 0) 0 n = Set.univ :=
          Set.eq_univ_of_forall fun z i hi => absurd hi (Nat.not_lt_zero _)
        rw [e', Set.image_univ]
      rw [e]
      exact hcon
    | succ t ih =>
      rw [hYs]
      exact hm t (Y t) ih
  -- the limit of the codes
  let y : ℕ → ℕ := fun s => Y (s + 1) s
  have hYy : ∀ t s, s < t → Y t s = y s := by
    intro t s hst
    induction t with
    | zero => exact absurd hst (Nat.not_lt_zero _)
    | succ t ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hst with h1 | h1
      · rw [hYs, Function.update_of_ne h1.ne]
        exact ih h1
      · subst h1
        rfl
  let z : ℕ → ℕ → ℕ := fun n i => y (Nat.pair n i)
  obtain ⟨n, n', hne⟩ : ∃ n n', f n (z n) ≠ f n' (z n') := by
    by_contra hall
    have hall' : ∀ n n', f n (z n) = f n' (z n') := fun n n' =>
      by_contra fun h1 => hall ⟨n, n', h1⟩
    have h1 : f 0 (z 0) ∈ ⋂ n, Set.range (f n) := Set.mem_iInter.2 fun n => ⟨z n, hall' n 0⟩
    rw [h] at h1
    exact h1
  -- by continuity the sets are close to their limit points
  have hcyl : ∀ n (U : Set α), IsOpen U → f n (z n) ∈ U →
      ∃ t, ∀ s ≥ t, f n '' C (Y s) s n ⊆ U := by
    intro n U hU hz
    obtain ⟨_, ⟨x, k, rfl⟩, hx, hk⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => ℕ).exists_subset_of_mem_open
        (show z n ∈ f n ⁻¹' U from hz) (hU.preimage (hf n))
    refine ⟨Nat.pair n k + 1, fun s hs => ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    refine hk (PiNat.mem_cylinder_iff.2 fun i hi => ?_)
    have h1 : Nat.pair n i < Nat.pair n k := Nat.pair_lt_pair_right n hi
    rw [hz' i (by omega), hYy s _ (by omega)]
    exact PiNat.mem_cylinder_iff.1 hx i hi
  obtain ⟨U, U', hU, hU', hzU, hzU', hd⟩ := t2_separation hne
  obtain ⟨t, ht⟩ := hcyl n U hU hzU
  obtain ⟨t', ht'⟩ := hcyl n' U' hU' hzU'
  have hnn : n' ≠ n := by
    rintro rfl
    exact hne rfl
  refine hY (max t t') ⟨fun k => if k = n then U else if k = n' then U' else Set.univ,
    fun k => ?_, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hU.measurableSet, hU'.measurableSet, MeasurableSet.univ]
  · dsimp only
    split_ifs with h1 h2
    · rw [h1]
      exact ht _ (le_max_left _ _)
    · rw [h2]
      exact ht' _ (le_max_right _ _)
    · exact Set.subset_univ _
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [Set.mem_iInter] at hx
    have h1 := hx n
    have h2 := hx n'
    simp only [if_true] at h1
    simp only [hnn, if_true, if_false] at h2
    exact Set.disjoint_left.1 hd h1 h2

/-- **Novikov's separation theorem.** Analytic sets with empty intersection are contained in Borel
sets with empty intersection. -/
theorem borelSeparated_of_analytic [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {A : ℕ → Set α} (hA : ∀ n, AnalyticSet (A n)) (h : ⋂ n, A n = ∅) :
    BorelSeparated A := by
  classical
  by_cases he : ∃ k, A k = ∅
  · obtain ⟨k, hk⟩ := he
    refine ⟨fun n => if n = k then ∅ else Set.univ, fun n => ?_, fun n => ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [MeasurableSet.empty, MeasurableSet.univ]
    · dsimp only
      split_ifs with h1
      · rw [h1, hk]
      · exact Set.subset_univ _
    · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      have h1 := Set.mem_iInter.1 hx k
      simp only [if_true] at h1
      exact h1
  · have hf : ∀ n, ∃ f : (ℕ → ℕ) → α, Continuous f ∧ Set.range f = A n := by
      intro n
      have h1 := hA n
      rw [AnalyticSet] at h1
      exact h1.resolve_left fun h2 => he ⟨n, h2⟩
    choose f hf hfA using hf
    have e : A = fun n => Set.range (f n) := funext fun n => (hfA n).symm
    rw [e] at h ⊢
    exact borelSeparated_range hf h

end Novikov

variable {V : Type*}

/-! ### Borel sets with finite sections -/

/-- **The finite case of the Lusin–Novikov theorem.** A Borel set in the square with finite sections
is a countable union of graphs of Borel partial functions. -/
theorem exists_partial_functions [MeasurableSpace V] [StandardBorelSpace V] {P : Set (V × V)}
    (hP : MeasurableSet P) (hfin : ∀ x, {y | (x, y) ∈ P}.Finite) :
    ∃ F : List Bool → Set (V × V), (∀ l, MeasurableSet (F l)) ∧ ⋃ l, F l = P ∧
      ∀ l x y y', (x, y) ∈ F l → (x, y') ∈ F l → y = y' := by
  classical
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated V
  have hbit : ∀ k, Measurable fun x => code x k := fun k => (measurable_pi_apply k).comp hcode
  letI := upgradeStandardBorel V
  -- `A n`: some two points of the section have codes with the same first `n` values
  let R : ℕ → Set (V × V × V) := fun n =>
    ({p | (p.1, p.2.1) ∈ P} ∩ {p | (p.1, p.2.2) ∈ P} ∩ {p | p.2.1 = p.2.2}ᶜ) ∩
      ⋂ k, ⋂ _ : k < n, {p | code p.2.1 k = code p.2.2 k}
  have hRm : ∀ n, MeasurableSet (R n) := by
    intro n
    have h1 : Measurable fun p : V × V × V => p.2.1 := measurable_fst.comp measurable_snd
    have h2 : Measurable fun p : V × V × V => p.2.2 := measurable_snd.comp measurable_snd
    refine (((hP.preimage (measurable_fst.prodMk h1)).inter
      (hP.preimage (measurable_fst.prodMk h2))).inter
        (measurableSet_eq_of_code hcode hinj h1 h2).compl).inter ?_
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((hbit k).comp h1) ((hbit k).comp h2)
  have hA : ∀ n, AnalyticSet (Prod.fst '' R n) := fun n => (hRm n).analyticSet_image measurable_fst
  have hR : ∀ n x, x ∈ Prod.fst '' R n ↔
      ∃ y y', (x, y) ∈ P ∧ (x, y') ∈ P ∧ y ≠ y' ∧ ∀ k < n, code y k = code y' k := by
    intro n x
    constructor
    · rintro ⟨⟨x, y, y'⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩
      simp only [Set.mem_iInter] at h4
      exact ⟨y, y', h1, h2, h3, h4⟩
    · rintro ⟨y, y', h1, h2, h3, h4⟩
      exact ⟨(x, y, y'), ⟨⟨⟨h1, h2⟩, h3⟩, by
        simp only [Set.mem_iInter]
        exact h4⟩, rfl⟩
  have hempty : ⋂ n, Prod.fst '' R n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [Set.mem_iInter] at hx
    -- finitely many codes are told apart by a common number of values
    have hk : ∀ p : V × V, ∃ k, p.1 ≠ p.2 → code p.1 k ≠ code p.2 k := by
      rintro ⟨y, y'⟩
      by_cases hy : y = y'
      · exact ⟨0, fun h' => absurd hy h'⟩
      · obtain ⟨k, hk⟩ : ∃ k, code y k ≠ code y' k := by
          by_contra hcon
          exact hy (hinj (funext fun k => by_contra fun h' => hcon ⟨k, h'⟩))
        exact ⟨k, fun _ => hk⟩
    choose k hk using hk
    let E := (hfin x).toFinset ×ˢ (hfin x).toFinset
    obtain ⟨y, y', h1, h2, h3, h4⟩ := (hR _ _).1 (hx (E.sup k + 1))
    refine hk (y, y') h3 (h4 _ (Nat.lt_succ_of_le (Finset.le_sup (f := k) ?_)))
    exact Finset.mem_product.2 ⟨(hfin x).mem_toFinset.2 h1, (hfin x).mem_toFinset.2 h2⟩
  obtain ⟨B, hBm, hAB, hB⟩ := borelSeparated_of_analytic hA hempty
  refine ⟨fun l => (P ∩ Prod.fst ⁻¹' (B l.length)ᶜ) ∩
    ⋂ k, ⋂ _ : k < l.length, {p | code p.2 k = l.getD k false}, fun l => ?_, ?_, ?_⟩
  · exact (hP.inter (measurable_fst (hBm _).compl)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((hbit k).comp measurable_snd) measurable_const)
  · ext ⟨x, y⟩
    constructor
    · intro h1
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 h1
      exact hl.1.1
    · intro h1
      obtain ⟨n, hn⟩ : ∃ n, x ∉ B n := by
        by_contra hcon
        have h2 : x ∈ ⋂ n, B n :=
          Set.mem_iInter.2 fun n => by_contra fun h3 => hcon ⟨n, h3⟩
        rw [hB] at h2
        exact h2
      refine Set.mem_iUnion.2 ⟨(List.range n).map (code y), ⟨h1, ?_⟩, ?_⟩
      · change x ∉ B _
        rw [List.length_map, List.length_range]
        exact hn
      · simp only [Set.mem_iInter, Set.mem_setOf_eq, List.length_map, List.length_range]
        intro k hk
        rw [List.getD_eq_getElem _ _ (by simpa using hk)]
        simp
  · rintro l x y y' ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h1', _⟩, h3'⟩
    by_contra hne
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at h3 h3'
    exact h2 (hAB _ ((hR _ _).2 ⟨y, y', h1, h1', hne, fun k hk => (h3 k hk).trans (h3' k hk).symm⟩))

/-! ### From partial functions to involutions -/

/-- Exchange the two members of each pair in `Q` and fix every other point. -/
noncomputable def swapAlong (Q : Set (V × V)) (x : V) : V :=
  open Classical in if h : ∃ y, (x, y) ∈ Q then h.choose else x

theorem swapAlong_eq {Q : Set (V × V)} (hQ : ∀ x y y', (x, y) ∈ Q → (x, y') ∈ Q → y = y') {x y : V}
    (h : (x, y) ∈ Q) : swapAlong Q x = y := by
  have h1 : ∃ y, (x, y) ∈ Q := ⟨y, h⟩
  rw [swapAlong, dif_pos h1]
  exact hQ x _ _ h1.choose_spec h

theorem swapAlong_of_not {Q : Set (V × V)} {x : V} (h : ¬∃ y, (x, y) ∈ Q) : swapAlong Q x = x := by
  rw [swapAlong, dif_neg h]

theorem swapAlong_swapAlong {Q : Set (V × V)}
    (hQ : ∀ x y y', (x, y) ∈ Q → (x, y') ∈ Q → y = y') (hs : ∀ x y, (x, y) ∈ Q → (y, x) ∈ Q)
    (x : V) : swapAlong Q (swapAlong Q x) = x := by
  by_cases h : ∃ y, (x, y) ∈ Q
  · obtain ⟨y, h⟩ := h
    rw [swapAlong_eq hQ h, swapAlong_eq hQ (hs _ _ h)]
  · rw [swapAlong_of_not h, swapAlong_of_not h]

theorem measurable_swapAlong [MeasurableSpace V] [StandardBorelSpace V] {Q : Set (V × V)}
    (hQm : MeasurableSet Q) (hQ : ∀ x y y', (x, y) ∈ Q → (x, y') ∈ Q → y = y') :
    Measurable (swapAlong Q) := by
  have hproj : ∀ B : Set V, MeasurableSet B →
      MeasurableSet (Prod.fst '' (Q ∩ Prod.snd ⁻¹' B)) := by
    intro B hB
    refine (hQm.inter (measurable_snd hB)).image_of_measurable_injOn measurable_fst ?_
    rintro ⟨x, y⟩ ⟨h1, _⟩ ⟨x', y'⟩ ⟨h2, _⟩ h3
    have h3 : x = x' := h3
    subst h3
    rw [hQ x y y' h1 h2]
  intro B hB
  have e : swapAlong Q ⁻¹' B = Prod.fst '' (Q ∩ Prod.snd ⁻¹' B) ∪
      B \ Prod.fst '' (Q ∩ Prod.snd ⁻¹' Set.univ) := by
    ext x
    by_cases h : ∃ y, (x, y) ∈ Q
    · obtain ⟨y, h⟩ := h
      rw [Set.mem_preimage, swapAlong_eq hQ h]
      constructor
      · intro hy
        exact Or.inl ⟨(x, y), ⟨h, hy⟩, rfl⟩
      · rintro (⟨⟨x', y'⟩, ⟨h1, h2⟩, h3⟩ | ⟨_, h1⟩)
        · have h3 : x' = x := h3
          subst h3
          rw [hQ _ _ _ h h1]
          exact h2
        · exact absurd ⟨(x, y), ⟨h, Set.mem_univ _⟩, rfl⟩ h1
    · rw [Set.mem_preimage, swapAlong_of_not h]
      constructor
      · intro hx
        refine Or.inr ⟨hx, ?_⟩
        rintro ⟨⟨x', y'⟩, ⟨h1, _⟩, h3⟩
        have h3 : x' = x := h3
        subst h3
        exact h ⟨y', h1⟩
      · rintro (⟨⟨x', y'⟩, ⟨h1, _⟩, h3⟩ | ⟨hx, _⟩)
        · have h3 : x' = x := h3
          subst h3
          exact absurd ⟨y', h1⟩ h
        · exact hx
  rw [e]
  exact (hproj B hB).union (hB.diff (hproj _ MeasurableSet.univ))

/-- **The presentation by involutions**, [KST99, Proposition 4.10], for locally finite Borel
graphs. -/
theorem exists_presentation [MeasurableSpace V] [StandardBorelSpace V] {G : SimpleGraph V}
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite) :
    ∃ τ : ℕ → V → V, IsPresentation G τ := by
  classical
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated V
  have hbit : ∀ k, Measurable fun x => code x k := fun k => (measurable_pi_apply k).comp hcode
  obtain ⟨F, hFm, hFG, hF⟩ := exists_partial_functions hG hlf
  have hFadj : ∀ l x y, (x, y) ∈ F l → G.Adj x y := by
    intro l x y h
    have h1 : (x, y) ∈ {p : V × V | G.Adj p.1 p.2} := by
      rw [← hFG]
      exact Set.mem_iUnion.2 ⟨l, h⟩
    exact h1
  -- edges in the graphs number `l` and, backwards, `l'`, whose ends differ in the bit `k`
  let S : List Bool × List Bool × ℕ → Set (V × V) := fun a =>
    (F a.1 ∩ Prod.swap ⁻¹' F a.2.1) ∩
      ({p | code p.1 a.2.2 = true} ∩ {p | code p.2 a.2.2 = false})
  have hSm : ∀ a, MeasurableSet (S a) := fun a =>
    ((hFm _).inter (measurable_swap (hFm _))).inter
      ((measurableSet_eq_fun ((hbit _).comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun ((hbit _).comp measurable_snd) measurable_const))
  let Q : List Bool × List Bool × ℕ → Set (V × V) := fun a => S a ∪ Prod.swap ⁻¹' S a
  have hQm : ∀ a, MeasurableSet (Q a) := fun a => (hSm a).union (measurable_swap (hSm a))
  have hQs : ∀ a x y, (x, y) ∈ Q a → (y, x) ∈ Q a := by
    rintro a x y (h | h)
    · exact Or.inr h
    · exact Or.inl h
  have hQf : ∀ a x y y', (x, y) ∈ Q a → (x, y') ∈ Q a → y = y' := by
    rintro ⟨l, l', k⟩ x y y' (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      (⟨⟨h1', h2'⟩, h3', h4'⟩ | ⟨⟨h1', h2'⟩, h3', h4'⟩)
    · exact hF _ _ _ _ h1 h1'
    · exact absurd ((show code x k = true from h3).symm.trans (show code x k = false from h4'))
        (by decide)
    · exact absurd ((show code x k = true from h3').symm.trans (show code x k = false from h4))
        (by decide)
    · exact hF _ _ _ _ h2 h2'
  have hQadj : ∀ a x y, (x, y) ∈ Q a → G.Adj x y := by
    rintro a x y (h | h)
    · exact hFadj _ _ _ h.1.1
    · exact (hFadj _ _ _ h.1.1).symm
  have hQcover : ∀ x y, G.Adj x y → ∃ a, (x, y) ∈ Q a := by
    intro x y h
    have hmem : ∀ x y, G.Adj x y → ∃ l, (x, y) ∈ F l := by
      intro x y h
      have h1 : (x, y) ∈ ⋃ l, F l := by
        rw [hFG]
        exact h
      exact Set.mem_iUnion.1 h1
    obtain ⟨l, hl⟩ := hmem x y h
    obtain ⟨l', hl'⟩ := hmem y x h.symm
    obtain ⟨k, hk⟩ : ∃ k, code x k ≠ code y k := by
      by_contra hcon
      exact h.ne (hinj (funext fun k => by_contra fun h' => hcon ⟨k, h'⟩))
    cases hx : code x k with
    | true =>
      refine ⟨(l, l', k), Or.inl ⟨⟨hl, hl'⟩, hx, ?_⟩⟩
      change code y k = false
      rw [hx] at hk
      cases hy : code y k with
      | true => exact absurd hy.symm hk
      | false => rfl
    | false =>
      refine ⟨(l', l, k), Or.inr ⟨⟨hl', hl⟩, ?_, hx⟩⟩
      change code y k = true
      rw [hx] at hk
      cases hy : code y k with
      | true => rfl
      | false => exact absurd hy.symm hk
  obtain ⟨a, ha⟩ := exists_surjective_nat (List Bool × List Bool × ℕ)
  refine ⟨fun i => swapAlong (Q (a i)), fun i => measurable_swapAlong (hQm _) (hQf _),
    fun i v => swapAlong_swapAlong (hQf _) (hQs _) v, fun v w => ⟨fun h => ⟨h.ne, ?_⟩, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hQcover v w h
    obtain ⟨i, rfl⟩ := ha b
    exact ⟨i, swapAlong_eq (hQf _) hb⟩
  · rintro ⟨hne, i, hi⟩
    by_cases h : ∃ y, (v, y) ∈ Q (a i)
    · obtain ⟨y, h⟩ := h
      rw [swapAlong_eq (hQf _) h] at hi
      rw [← hi]
      exact hQadj _ _ _ h
    · rw [swapAlong_of_not h] at hi
      exact absurd hi hne

end Paper1
