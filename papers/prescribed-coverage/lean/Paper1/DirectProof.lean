import Paper1.Removal
import Paper1.TheoremB
import Paper1.TheoremCb

/-!
# Paper 1: the direct proof of Theorem B (end of Section 7.4)

After Steps 1 and 2 of Section 7.4 the paper gives a second proof of Step 3. It uses the removal lemma of
Kastner and Lyons (`removal_lemma`) instead of Theorem C(c), and it needs no auxiliary topology. At each step
an edge is chosen at every remaining point of one sparse set, and the choice is Borel because countably many
Borel tests decide which edges are allowed.

`IsPresentation.direct_step3` is this proof of Step 3. `theoremB_direct` is Theorem B once more, proved in
this way.
-/

namespace Paper1

open MeasureTheory

/-! ### Words that stay in the remaining set -/

section Stays

variable {V : Type*}

/-- All intermediate points and the end of a word stay in `W`. -/
def Stays (τ : ℕ → V → V) (W : Set V) : List ℕ → V → Prop
  | [], x => x ∈ W
  | i :: w, x => Stays τ W w x ∧ τ i (word τ w x) ∈ W

variable [MeasurableSpace V] {G : SimpleGraph V} {τ : ℕ → V → V} {W : Set V}

theorem measurableSet_stays (hτ : ∀ i, Measurable (τ i)) (hW : MeasurableSet W) :
    ∀ w : List ℕ, MeasurableSet {x | Stays τ W w x}
  | [] => hW
  | i :: w => (measurableSet_stays hτ hW w).inter ((hτ i).comp (measurable_word hτ w) hW)

/-- The words visit the whole ball, since every path there is realized by a word. -/
theorem IsPresentation.exists_stays (h : IsPresentation G τ) {x : V} (hx : x ∈ W) {r : ℕ} :
    ∀ {y : V}, y ∈ ball G W {x} r → ∃ w : List ℕ, w.length ≤ r ∧ Stays τ W w x ∧ word τ w x = y := by
  induction r with
  | zero =>
    intro y hy
    have hy : y = x := hy
    exact ⟨[], le_rfl, hx, hy.symm⟩
  | succ r ih =>
    rintro y (hy | ⟨hyW, z, hz, hzy⟩)
    · obtain ⟨w, h1, h2⟩ := ih hy
      exact ⟨w, h1.trans (Nat.le_succ r), h2⟩
    · obtain ⟨w, h1, h2, rfl⟩ := ih hz
      obtain ⟨_, i, rfl⟩ := (h.adj _ _).1 hzy
      exact ⟨i :: w, by rw [List.length_cons]; omega, ⟨h2, hyW⟩, rfl⟩

theorem IsPresentation.mem_ball_of_stays (h : IsPresentation G τ) {x : V} :
    ∀ w : List ℕ, Stays τ W w x → word τ w x ∈ ball G W {x} w.length := by
  intro w
  induction w with
  | nil => exact fun _ => mem_ball_self x 0
  | cons i w ih =>
    rintro ⟨h1, h2⟩
    rcases h.step i (word τ w x) with e | e
    · change τ i (word τ w x) ∈ _
      rw [e]
      exact ball_mono (Nat.le_succ _) (ih h1)
    · exact ball_succ_of_adj (ih h1) h2 e

end Stays

/-! ### The Borel choice of an edge -/

section Choice

variable {V : Type*}

/-- **A successful list** (end of Section 7.4). `S` is a finite set of pairs of words. Evaluated at the
center `x` they propose the endpoints of finitely many edges, each edge in both directions. The endpoints
remain in `W`, the pairs are edges of the graph, every endpoint belongs to one edge only, and the endpoints
cover the ball of radius `r` about `x` in `G ↾ W`. The edge at `x` is given by the involution `τ i`. -/
structure Successful (G : SimpleGraph V) (τ : ℕ → V → V) (W : Set V) (r i : ℕ)
    (S : Finset (List ℕ × List ℕ)) (x : V) : Prop where
  edge : ∀ q, q ∈ S → word τ q.1 x ∈ W ∧ G.Adj (word τ q.1 x) (word τ q.2 x)
  symm : ∀ q, q ∈ S → ∃ q', q' ∈ S ∧ word τ q'.1 x = word τ q.2 x ∧ word τ q'.2 x = word τ q.1 x
  unique : ∀ q, q ∈ S → ∀ q', q' ∈ S → word τ q.1 x = word τ q'.1 x → word τ q.2 x = word τ q'.2 x
  covers : ∀ w : List ℕ, w.length ≤ r → Stays τ W w x → ∃ q, q ∈ S ∧ word τ q.1 x = word τ w x
  center : ∃ q, q ∈ S ∧ word τ q.1 x = x ∧ word τ q.2 x = τ i x

variable [MeasurableSpace V] {G : SimpleGraph V} {τ : ℕ → V → V} {W : Set V}

/-- **The Borel tests.** For a fixed list the set of centers at which it succeeds is Borel. -/
theorem IsPresentation.measurableSet_successful [StandardBorelSpace V] (h : IsPresentation G τ)
    (hW : MeasurableSet W) (r i : ℕ) (S : Finset (List ℕ × List ℕ)) :
    MeasurableSet {x | Successful G τ W r i S x} := by
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated V
  have heq : ∀ {f g : V → V}, Measurable f → Measurable g → Measurable fun x => f x = g x :=
    fun hf hg => measurableSet_setOf.1 (measurableSet_eq_of_code hcode hinj hf hg)
  have hw : ∀ w, Measurable (word τ w) := measurable_word h.measurable
  have hmem : ∀ w, Measurable fun x => word τ w x ∈ W := fun w => measurableSet_setOf.1 (hw w hW)
  have hadj : ∀ u v, Measurable fun x => G.Adj (word τ u x) (word τ v x) := by
    intro u v
    simp only [h.adj]
    exact (heq (hw u) (hw v)).not.and
      (Measurable.exists fun k => heq ((h.measurable k).comp (hw u)) (hw v))
  have e : Successful G τ W r i S = fun x =>
      (∀ q, q ∈ S → word τ q.1 x ∈ W ∧ G.Adj (word τ q.1 x) (word τ q.2 x)) ∧
      (∀ q, q ∈ S → ∃ q', q' ∈ S ∧ word τ q'.1 x = word τ q.2 x ∧ word τ q'.2 x = word τ q.1 x) ∧
      (∀ q, q ∈ S → ∀ q', q' ∈ S → word τ q.1 x = word τ q'.1 x → word τ q.2 x = word τ q'.2 x) ∧
      (∀ w : List ℕ, w.length ≤ r → Stays τ W w x → ∃ q, q ∈ S ∧ word τ q.1 x = word τ w x) ∧
      ∃ q, q ∈ S ∧ word τ q.1 x = x ∧ word τ q.2 x = τ i x :=
    funext fun x => propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, h3, h4, h5⟩⟩
  refine measurableSet_setOf.2 ?_
  rw [e]
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_)))
  · exact Measurable.forall fun q => measurable_const.imp ((hmem q.1).and (hadj q.1 q.2))
  · exact Measurable.forall fun q => measurable_const.imp (Measurable.exists fun q' =>
      measurable_const.and ((heq (hw q'.1) (hw q.2)).and (heq (hw q'.2) (hw q.1))))
  · exact Measurable.forall fun q => measurable_const.imp (Measurable.forall fun q' =>
      measurable_const.imp ((heq (hw q.1) (hw q'.1)).imp (heq (hw q.2) (hw q'.2))))
  · exact Measurable.forall fun w => measurable_const.imp
      ((measurableSet_setOf.1 (measurableSet_stays h.measurable hW w)).imp
        (Measurable.exists fun q => measurable_const.and (heq (hw q.1) (hw w))))
  · exact Measurable.exists fun q => measurable_const.and
      ((heq (hw q.1) measurable_id).and (heq (hw q.2) (h.measurable i)))

/-- A successful list gives a matching that covers the ball and contains the edge at the center. -/
theorem Successful.extends {r i : ℕ} {S : Finset (List ℕ × List ℕ)} {x : V}
    (hS : Successful G τ W r i S x) (h : IsPresentation G τ) (hx : x ∈ W) :
    ExtendsOverBall G W r x (τ i x) := by
  classical
  let μ : V → V := fun y => if hy : ∃ q, q ∈ S ∧ word τ q.1 x = y then word τ hy.choose.2 x else y
  have hμ : ∀ q ∈ S, μ (word τ q.1 x) = word τ q.2 x := by
    intro q hq
    have hy : ∃ q', q' ∈ S ∧ word τ q'.1 x = word τ q.1 x := ⟨q, hq, rfl⟩
    have h1 : μ (word τ q.1 x) = word τ hy.choose.2 x := dif_pos hy
    rw [h1]
    exact hS.unique _ hy.choose_spec.1 q hq hy.choose_spec.2
  refine ⟨S.image fun q => word τ q.1 x, μ, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q', hq', h1, h2⟩ := hS.symm q hq
    obtain ⟨h3, h4⟩ := hS.edge q hq
    rw [hμ q hq]
    refine ⟨h3, Finset.mem_image.2 ⟨q', hq', h1⟩, h4, ?_⟩
    rw [← h1, hμ q' hq', h2]
  · obtain ⟨w, h1, h2, rfl⟩ := h.exists_stays hx hy
    obtain ⟨q, hq, h3⟩ := hS.covers w h1 h2
    exact Finset.mem_image.2 ⟨q, hq, h3⟩
  · obtain ⟨q, hq, h1, h2⟩ := hS.center
    have h3 := hμ q hq
    rwa [h1, h2] at h3

/-- A successful finite list exists. Take the edges of an ordinary matching incident to this finite ball. -/
theorem IsPresentation.exists_successful (h : IsPresentation G τ)
    (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {μ : V → V} (hμ : IsMatchingOn G W μ) {x : V}
    (hx : x ∈ W) (r : ℕ) : ∃ i S, Successful G τ W r i S x := by
  classical
  have hB : (ball G W {x} r).Finite ∧ ball G W {x} r ⊆ W := by
    letI : TopologicalSpace V := ⊥
    exact ball_finite hlf (Set.finite_singleton x) (Set.singleton_subset_iff.2 hx) r
  obtain ⟨hfin, hBW⟩ := hB
  -- the ball and the partners of its points
  let A : Finset V := hfin.toFinset ∪ hfin.toFinset.image μ
  have hA : ∀ y, y ∈ A ↔ y ∈ ball G W {x} r ∨ ∃ z ∈ ball G W {x} r, μ z = y := by
    intro y
    simp only [A, Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_image]
  have hAW : ∀ y ∈ A, y ∈ W := by
    intro y hy
    rcases (hA y).1 hy with h1 | ⟨z, hz, rfl⟩
    · exact hBW h1
    · exact hμ.mem z (hBW hz)
  have hAμ : ∀ y ∈ A, μ y ∈ A := by
    intro y hy
    rcases (hA y).1 hy with h1 | ⟨z, hz, rfl⟩
    · exact (hA _).2 (Or.inr ⟨y, h1, rfl⟩)
    · rw [hμ.invol z (hBW hz)]
      exact (hA _).2 (Or.inl hz)
  have hword : ∀ y, ∃ w : List ℕ, y ∈ A → word τ w x = y := by
    intro y
    by_cases hy : y ∈ A
    · have h1 : G.Reachable x y := by
        rcases (hA y).1 hy with h1 | ⟨z, hz, rfl⟩
        · exact reachable_of_mem_ball h1
        · exact (reachable_of_mem_ball hz).trans (hμ.adj z (hBW hz)).reachable
      obtain ⟨w, hw⟩ := h.reachable.1 h1
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h' => absurd h' hy⟩
  choose wd hwd using hword
  obtain ⟨_, i, hi⟩ := (h.adj _ _).1 (hμ.adj x hx)
  refine ⟨i, A.image fun y => (wd y, wd (μ y)), ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    change word τ (wd y) x ∈ W ∧ G.Adj (word τ (wd y) x) (word τ (wd (μ y)) x)
    rw [hwd y hy, hwd _ (hAμ y hy)]
    exact ⟨hAW y hy, hμ.adj y (hAW y hy)⟩
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨_, Finset.mem_image_of_mem _ (hAμ y hy), rfl, ?_⟩
    change word τ (wd (μ (μ y))) x = word τ (wd y) x
    rw [hμ.invol y (hAW y hy)]
  · intro q hq q' hq' h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hq'
    have h1 : word τ (wd y) x = word τ (wd y') x := h1
    rw [hwd y hy, hwd y' hy'] at h1
    rw [h1]
  · intro w hw hs
    have h1 : word τ w x ∈ A := (hA _).2 (Or.inl (ball_mono hw (h.mem_ball_of_stays w hs)))
    exact ⟨_, Finset.mem_image_of_mem _ h1, hwd _ h1⟩
  · have h1 : x ∈ A := (hA x).2 (Or.inl (mem_ball_self x r))
    refine ⟨_, Finset.mem_image_of_mem _ h1, hwd x h1, ?_⟩
    change word τ (wd (μ x)) x = τ i x
    rw [hwd _ (hAμ x h1), hi]

/-- **The Borel choice** (end of Section 7.4). `X` is a Borel set of centers in the Borel set `W`, and `G ↾ W`
satisfies Tutte's condition. Then there is a choice of involutions on Borel pieces of `X` such that the edge
at each center `x` extends to a matching covering the ball of radius `r` about `x`. -/
theorem IsPresentation.exists_borel_choice [StandardBorelSpace V] (h : IsPresentation G τ)
    (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) (hW : MeasurableSet W) (hT : Tutte G W)
    {X : Set V} (hX : MeasurableSet X) (hXW : X ⊆ W) (r : ℕ) :
    ∃ c : V → ℕ, (∀ i, MeasurableSet {x | x ∈ X ∧ c x = i}) ∧
      ∀ x ∈ X, ExtendsOverBall G W r x (τ (c x) x) := by
  classical
  obtain ⟨μ, hμ⟩ := exists_matching_of_tutte hlf hT
  let Q : ℕ → Set V := fun i => {x | ∃ S, Successful G τ W r i S x}
  have hQ : ∀ i, MeasurableSet (Q i) := by
    intro i
    have e : Q i = ⋃ S, {x | Successful G τ W r i S x} := by
      ext x
      simp [Q]
    rw [e]
    exact MeasurableSet.iUnion fun S => h.measurableSet_successful hW r i S
  have hex : ∀ x ∈ X, ∃ i, x ∈ Q i := fun x hx => h.exists_successful hlf hμ (hXW hx) r
  -- the first involution for which some list succeeds
  let c : V → ℕ := fun x => if hx : ∃ i, x ∈ Q i then Nat.find hx else 0
  have hc : ∀ x ∈ X, x ∈ Q (c x) ∧ ∀ k < c x, x ∉ Q k := by
    intro x hx
    have h1 : c x = Nat.find (hex x hx) := dif_pos (hex x hx)
    rw [h1]
    exact ⟨Nat.find_spec (hex x hx), fun k hk => Nat.find_min (hex x hx) hk⟩
  refine ⟨c, fun i => ?_, fun x hx => ?_⟩
  · have e : {x | x ∈ X ∧ c x = i} = X ∩ (Q i \ ⋃ k, ⋃ _ : k < i, Q k) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, not_exists]
      refine and_congr_right fun hx => ?_
      obtain ⟨h1, h2⟩ := hc x hx
      constructor
      · rintro rfl
        exact ⟨h1, h2⟩
      · rintro ⟨h3, h4⟩
        rcases Nat.lt_trichotomy (c x) i with h5 | h5 | h5
        · exact absurd h1 (h4 _ h5)
        · exact h5
        · exact absurd h3 (h2 _ h5)
    rw [e]
    exact hX.inter ((hQ i).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hQ k))
  · obtain ⟨S, hS⟩ := (hc x hx).1
    exact hS.extends h (hXW hx)

end Choice

/-! ### The induction -/

section Induction

variable {V : Type*} [MeasurableSpace V] {G : SimpleGraph V} {τ : ℕ → V → V}

/-- An invariant set keeps the margin, because every test in `Y` is also a test in `V`. -/
theorem cutoffMargin_of_invariant {Y : Set V} (hY : ∀ v w, G.Adj v w → v ∈ Y → w ∈ Y) {e : ℝ} {t : ℕ}
    (h : T G e t) : CutoffMargin G Y e t := by
  intro S C _ hC
  refine h S C fun c hc => ?_
  have h1 := hC c hc
  exact ⟨h1.odd, fun _ _ => Set.mem_univ _, h1.disj, h1.conn, fun x hx y _ hxy =>
    h1.closed x hx y (hY x y hxy (h1.sub x hx)) hxy⟩

/-- **One step of the direct proof** (end of Section 7.4). `X` is the set of the remaining points of one
sparse set. The chosen edges are disjoint, their endpoints form a Borel set, and the rest of the graph
satisfies `T(a', r)`. The last two statements say that each removed point has exactly one partner. -/
theorem IsPresentation.direct_step [StandardBorelSpace V] (h : IsPresentation G τ)
    (hlf : ∀ v, {w | G.Adj v w}.Finite) {W X : Set V} (hW : MeasurableSet W) (hX : MeasurableSet X)
    (hXW : X ⊆ W) {a a' : ℝ} {k r : ℕ} (hT : CutoffMargin G W a k) (ha' : 0 ≤ a') (haa : a' < a)
    (hk : k ≤ r) (hr : 2 / (a - a') ≤ r)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, y ∈ ball G W {x} (2 * r) → y = x) :
    ∃ c : V → ℕ, (∀ i, MeasurableSet {x | x ∈ X ∧ c x = i}) ∧
      (∀ x ∈ X, τ (c x) x ∈ W ∧ G.Adj x (τ (c x) x)) ∧
      MeasurableSet (X ∪ (fun x => τ (c x) x) '' X) ∧
      CutoffMargin G (W \ (X ∪ (fun x => τ (c x) x) '' X)) a' r ∧
      ∀ v w w', (v ∈ X ∧ w = τ (c v) v ∨ w ∈ X ∧ v = τ (c w) w) →
        (v ∈ X ∧ w' = τ (c v) v ∨ w' ∈ X ∧ v = τ (c w') w') → w = w' := by
  have hlfW : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite := fun a _ => (hlf a).subset fun b hb => hb.2
  have hr0 : (0 : ℝ) < r := (div_pos two_pos (sub_pos.2 haa)).trans_le hr
  have hr1 : 1 ≤ r := by exact_mod_cast hr0
  obtain ⟨c, hc, hext⟩ := h.exists_borel_choice hlfW hW hT.tutte hX hXW r
  have hadj : ∀ x ∈ X, τ (c x) x ∈ W ∧ G.Adj x (τ (c x) x) := fun x hx => (hext x hx).adj
  refine ⟨c, hc, hadj, ?_, removal_lemma hlfW hT ha' haa hk hr hXW hsep hext, ?_⟩
  · -- an involution maps a Borel piece to its preimage
    have e : (fun x => τ (c x) x) '' X = ⋃ i, τ i ⁻¹' {x | x ∈ X ∧ c x = i} := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c x, by rw [h.invol]; exact ⟨hx, rfl⟩⟩
      · rintro ⟨i, hy, hi⟩
        exact ⟨τ i y, hy, by rw [hi, h.invol]⟩
    rw [e]
    exact hX.union (MeasurableSet.iUnion fun i => h.measurable i (hc i))
  · -- two centers cannot share a vertex, and a center is not the partner of another one
    have h1 : ∀ x ∈ X, τ (c x) x ∉ X := by
      intro x hx hx'
      have h2 := hsep x hx _ hx' (ball_mono (by omega) (mem_ball_one (hadj x hx).1 (hadj x hx).2))
      exact (hadj x hx).2.ne h2.symm
    rintro v w w' (⟨hv, rfl⟩ | ⟨hw, rfl⟩) (⟨hv', rfl⟩ | ⟨hw', h2⟩)
    · rfl
    · exact absurd (h2 ▸ hv) (h1 w' hw')
    · exact absurd hv' (h1 w hw)
    · refine (hsep w hw w' hw' (ball_mono (by omega) (ball_succ_of_adj
        (mem_ball_one (hadj w hw).1 (hadj w hw).2) (hXW hw') ?_))).symm
      rw [h2]
      exact (hadj w' hw').2.symm

/-- **The direct proof of Step 3** (end of Section 7.4). `Y` is an invariant Borel set covered by Borel sets
`C j`, and distinct points of `C j` have distance greater than `2 t_{j+1}`. The cutoffs `t_j` do not decrease,
and the sum of `2 / t_j` over `j ≥ 1` is less than `e`. If `G` satisfies `T(e, t_0)`, then `G ↾ Y` has a Borel
perfect matching. Theorem C(c) is not used. -/
theorem IsPresentation.direct_step3 [StandardBorelSpace V] (h : IsPresentation G τ)
    (hlf : ∀ v, {w | G.Adj v w}.Finite) {e : ℝ} {t : ℕ → ℕ} (ht : ∀ j, 1 ≤ t j)
    (hT : T G e (t 0)) (hmono : ∀ j, t j ≤ t (j + 1))
    (hsum : ∀ n, ∑ j ∈ Finset.range n, 2 * ((1 : ℕ) : ℝ) / t (j + 1) ≤ e) {Y : Set V}
    (hYm : MeasurableSet Y) (hYi : ∀ v w, G.Adj v w → v ∈ Y → w ∈ Y) {C : ℕ → Set V}
    (hCm : ∀ j, MeasurableSet (C j))
    (hCsep : ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, y ∈ ball G Set.univ {x} (2 * t (j + 1)) → y = x)
    (hYC : Y ⊆ ⋃ j, C j) : ∃ M, IsBorelPerfectMatching G Y M := by
  classical
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated V
  -- the margins `a_j`
  let ε : ℕ → ℝ := fun j => e - ∑ i ∈ Finset.range j, 2 * ((1 : ℕ) : ℝ) / t (i + 1)
  have hε0 : ∀ j, 0 ≤ ε j := fun j => sub_nonneg.2 (hsum j)
  have hε : ∀ j, ε j - ε (j + 1) = 2 / t (j + 1) := fun j => by
    simp only [ε, Finset.sum_range_succ, Nat.cast_one, mul_one]
    ring
  have htpos : ∀ j, (0 : ℝ) < t (j + 1) := fun j => by exact_mod_cast ht (j + 1)
  -- one step, for any remaining set
  have step : ∀ (j : ℕ) (W : Set V), ∃ c : V → ℕ, MeasurableSet W ∧ CutoffMargin G W (ε j) (t j) →
      (∀ i, MeasurableSet {x | x ∈ W ∩ C j ∧ c x = i}) ∧
      (∀ x ∈ W ∩ C j, τ (c x) x ∈ W ∧ G.Adj x (τ (c x) x)) ∧
      MeasurableSet (W ∩ C j ∪ (fun x => τ (c x) x) '' (W ∩ C j)) ∧
      CutoffMargin G (W \ (W ∩ C j ∪ (fun x => τ (c x) x) '' (W ∩ C j))) (ε (j + 1)) (t (j + 1)) ∧
      ∀ v w w', (v ∈ W ∩ C j ∧ w = τ (c v) v ∨ w ∈ W ∩ C j ∧ v = τ (c w) w) →
        (v ∈ W ∩ C j ∧ w' = τ (c v) v ∨ w' ∈ W ∩ C j ∧ v = τ (c w') w') → w = w' := by
    intro j W
    by_cases hWT : MeasurableSet W ∧ CutoffMargin G W (ε j) (t j)
    · obtain ⟨hW, hTW⟩ := hWT
      have h1 : 0 < ε j - ε (j + 1) := by
        rw [hε]
        exact div_pos two_pos (htpos j)
      have h2 : 2 / (ε j - ε (j + 1)) ≤ t (j + 1) := by
        rw [hε, div_div_cancel₀ two_ne_zero]
      obtain ⟨c, hc⟩ := h.direct_step hlf hW (hW.inter (hCm j)) Set.inter_subset_left hTW
        (hε0 (j + 1)) (sub_pos.1 h1) (hmono j) h2 fun x hx y hy hxy =>
          hCsep j x hx.2 y hy.2 (ball_mono_left (Set.subset_univ W) _ hxy)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' hWT⟩
  choose c hc using step
  -- the remaining sets, the centers of step `j`, and the removed sets
  let W : ℕ → Set V := fun n => Nat.rec Y
    (fun j W => W \ (W ∩ C j ∪ (fun x => τ (c j W x) x) '' (W ∩ C j))) n
  let X : ℕ → Set V := fun j => W j ∩ C j
  let p : ℕ → V → V := fun j x => τ (c j (W j) x) x
  let Z : ℕ → Set V := fun j => X j ∪ p j '' X j
  have hWs : ∀ j, W (j + 1) = W j \ Z j := fun _ => rfl
  have hW : ∀ j, MeasurableSet (W j) ∧ CutoffMargin G (W j) (ε j) (t j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hYm, ?_⟩
      have h1 : ε 0 = e := by simp [ε]
      rw [h1]
      exact cutoffMargin_of_invariant hYi hT
    | succ j ih =>
      obtain ⟨_, _, h1, h2, _⟩ := hc j (W j) ih
      rw [hWs]
      exact ⟨ih.1.diff h1, h2⟩
  have hXm : ∀ j i, MeasurableSet {x | x ∈ X j ∧ c j (W j) x = i} := fun j =>
    (hc j (W j) (hW j)).1
  have hadj : ∀ j, ∀ x ∈ X j, p j x ∈ W j ∧ G.Adj x (p j x) := fun j => (hc j (W j) (hW j)).2.1
  -- the matching of step `j`
  let R : ℕ → V → V → Prop := fun j v w => v ∈ X j ∧ w = p j v ∨ w ∈ X j ∧ v = p j w
  have hRuniq : ∀ j v w w', R j v w → R j v w' → w = w' := fun j => (hc j (W j) (hW j)).2.2.2.2
  have hRZ : ∀ j v w, R j v w → v ∈ Z j := by
    rintro j v w (⟨hv, _⟩ | ⟨hw, rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨w, hw, rfl⟩
  have hZR : ∀ j, ∀ v ∈ Z j, ∃ w, R j v w := by
    rintro j v (hv | ⟨x, hx, rfl⟩)
    · exact ⟨p j v, Or.inl ⟨hv, rfl⟩⟩
    · exact ⟨x, Or.inr ⟨hx, rfl⟩⟩
  have hZW : ∀ j, Z j ⊆ W j := by
    rintro j v (hv | ⟨x, hx, rfl⟩)
    · exact hv.1
    · exact (hadj j x hx).1
  have hanti : ∀ i j, i ≤ j → W j ⊆ W i := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | step _ ih =>
      rw [hWs]
      exact Set.sdiff_subset.trans ih
  have hdisj : ∀ i j v, i < j → v ∈ Z i → v ∉ W j := by
    intro i j v hij hv hvj
    have h1 := hanti (i + 1) j hij hvj
    rw [hWs] at h1
    exact h1.2 hv
  -- every vertex belongs to some `C_j`, so it is matched by its step at the latest
  have hcov : ∀ v ∈ Y, ∃ j, v ∈ Z j := by
    intro v hv
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hYC hv)
    by_contra! hcon
    have h1 : ∀ i, v ∈ W i := by
      intro i
      induction i with
      | zero => exact hv
      | succ i ih =>
        rw [hWs]
        exact ⟨ih, hcon i⟩
    exact hcon j (Or.inl ⟨h1 j, hj⟩)
  refine ⟨{q | ∃ j, R j q.1 q.2}, ?_, ?_, ?_, ?_⟩
  · -- the matching is Borel
    have h1 : ∀ j, MeasurableSet {q : V × V | q.1 ∈ X j ∧ q.2 = p j q.1} := by
      intro j
      have e : {q : V × V | q.1 ∈ X j ∧ q.2 = p j q.1} =
          ⋃ i, (Prod.fst ⁻¹' {x | x ∈ X j ∧ c j (W j) x = i}) ∩ {q | q.2 = τ i q.1} := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨_, ⟨h1, rfl⟩, h2⟩
        · rintro ⟨i, ⟨h1, rfl⟩, h2⟩
          exact ⟨h1, h2⟩
      rw [e]
      exact MeasurableSet.iUnion fun i => (measurable_fst (hXm j i)).inter
        (measurableSet_eq_of_code hcode hinj measurable_snd ((h.measurable i).comp measurable_fst))
    have e : {q : V × V | ∃ j, R j q.1 q.2} = ⋃ j, ({q | q.1 ∈ X j ∧ q.2 = p j q.1} ∪
        Prod.swap ⁻¹' {q | q.1 ∈ X j ∧ q.2 = p j q.1}) := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_union, Set.mem_preimage, Prod.fst_swap,
        Prod.snd_swap]
      rfl
    rw [e]
    exact MeasurableSet.iUnion fun j => (h1 j).union (measurable_swap (h1 j))
  · rintro v w ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  · rintro v w ⟨j, ⟨hv, hw⟩ | ⟨hw, hv⟩⟩
    · have hw : w = p j v := hw
      subst hw
      exact ⟨hanti 0 j (Nat.zero_le j) hv.1, hanti 0 j (Nat.zero_le j) (hadj j v hv).1, (hadj j v hv).2⟩
    · have hv : v = p j w := hv
      subst hv
      exact ⟨hanti 0 j (Nat.zero_le j) (hadj j w hw).1, hanti 0 j (Nat.zero_le j) hw.1,
        (hadj j w hw).2.symm⟩
  · intro v hv
    obtain ⟨j, hj⟩ := hcov v hv
    obtain ⟨w, hw⟩ := hZR j v hj
    refine ⟨w, ⟨j, hw⟩, ?_⟩
    rintro w' ⟨j', hw'⟩
    have hj' := hRZ j' v w' hw'
    rcases Nat.lt_trichotomy j j' with h1 | h1 | h1
    · exact absurd (hZW j' hj') (hdisj j j' v h1 hj)
    · subst h1
      exact (hRuniq j v w w' hw hw').symm
    · exact absurd (hZW j hj) (hdisj j' j v h1 hj')

end Induction

/-- **Theorem B, by the direct proof** (end of Section 7.4). The statement is that of `theoremB`. Steps 1 and 2
of Section 7.4 are the same, and Step 3 uses the removal lemma of Kastner and Lyons instead of Theorem
C(c). -/
theorem theoremB_direct {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite)
    {e : ℝ} (he : 0 < e) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hT : T G e t₀)
    {𝒯 : Set (TopologicalSpace V)} (h𝒯 : 𝒯.Countable) (hP : ∀ t ∈ 𝒯, @PolishSpace V t)
    (hB : ∀ t ∈ 𝒯, @BorelSpace V t _) {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ IsInvariant G Y ∧ (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧
      (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧ ∃ M, IsBorelPerfectMatching G Y M := by
  obtain ⟨τ, hτ⟩ := exists_presentation hG hlf
  haveI : Countable 𝒯 := h𝒯
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, MeasurableSet.empty, isInvariant_iff.2 fun v => (hV.false v).elim,
      fun c _ v => (hV.false v).elim, fun t _ => ?_, ∅, MeasurableSet.empty,
      fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
    letI := t
    rw [Set.eq_empty_of_isEmpty (∅ᶜ : Set V)]
    exact IsMeagre.empty
  obtain ⟨t, ht0, htmono, ht1, hsum⟩ := exists_cutoffs he ht₀
  -- Steps 1 and 2, with the distances `s_j = 2 t_j`
  obtain ⟨Y, C, hCm, hCsep, hYA, hYm, hYτ, hYD, hYr⟩ :=
    hτ.exists_sparse_invariant hlf (fun t : 𝒯 => t.1) (fun t => hP t.1 t.2) (fun t => hB t.1 t.2)
      (h𝒞.image fun c => c.nonempty_supp.some) fun j => 2 * t (j + 1)
  have hYi : ∀ v w, G.Adj v w → v ∈ Y → w ∈ Y := by
    intro v w hvw hv
    obtain ⟨_, i, rfl⟩ := (hτ.adj _ _).1 hvw
    exact hYτ v hv i
  -- Step 3
  have hM := hτ.direct_step3 hlf (t := t) ht1 (by rw [ht0]; exact hT) htmono
    (fun n => (hsum n).trans (by linarith)) hYm hYi hCm
    hCsep hYA
  refine ⟨Y, hYm, isInvariant_iff.2 hYi, fun c hc v hv => ?_, fun t ht => ?_, hM⟩
  · refine hYD _ (Set.mem_image_of_mem _ hc) v (SimpleGraph.ConnectedComponent.exact ?_)
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 c.nonempty_supp.some_mem).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hv).symm
  · letI := t
    change Yᶜᶜ ∈ residual V
    rw [compl_compl]
    exact hYr ⟨t, ht⟩

end Paper1
