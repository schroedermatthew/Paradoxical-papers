import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Paper 1: tests, margins, matchings, and Lemma 3.2

`G` is a simple graph on `V`, and `W` is the set of vertices still present. So `G` together with
`W` plays the role of the induced graph `G ↾ W` in the paper.
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- `c` is a finite odd component of `(G ↾ W) - S`. -/
structure IsOddComp (G : SimpleGraph V) (W : Set V) (S c : Finset V) : Prop where
  odd : Odd c.card
  sub : ∀ x ∈ c, x ∈ W
  disj : ∀ x ∈ c, x ∉ S
  conn : (G.induce (c : Set V)).Connected
  closed : ∀ x ∈ c, ∀ y ∈ W, G.Adj x y → y ∈ c ∨ y ∈ S

/-- Tutte's condition: every test has nonnegative surplus. -/
def Tutte (G : SimpleGraph V) (W : Set V) : Prop :=
  ∀ (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W) →
    (∀ c ∈ C, IsOddComp G W S c) → C.card ≤ S.card

/-- `e` is a Tutte margin of `G ↾ W`: this is `T(e,1)` of Definition 1.1. -/
def TutteMargin (G : SimpleGraph V) (W : Set V) (e : ℝ) : Prop :=
  ∀ (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W) →
    (∀ c ∈ C, IsOddComp G W S c) →
    e * ((S.card : ℝ) + ∑ c ∈ C, (c.card : ℝ)) ≤ (S.card : ℝ) - C.card

/-- `m` sends each vertex of `W` to its partner in a perfect matching of `G ↾ W`. -/
structure IsMatchingOn (G : SimpleGraph V) (W : Set V) (m : V → V) : Prop where
  mem : ∀ x ∈ W, m x ∈ W
  adj : ∀ x ∈ W, G.Adj x (m x)
  invol : ∀ x ∈ W, m (m x) = x

/-- A property that spreads along edges inside a component holds on all of it. -/
theorem IsOddComp.induct {S c : Finset V} (h : IsOddComp G W S c) {p : V → Prop} {a : V}
    (ha : a ∈ c) (h0 : p a) (step : ∀ x ∈ c, ∀ y ∈ c, G.Adj x y → p x → p y) :
    ∀ x ∈ c, p x := by
  intro x hx
  have key : ∀ (u v : (c : Set V)), (G.induce (c : Set V)).Walk u v → p u → p v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      exact fun hu => ih (step _ (Finset.mem_coe.1 (Subtype.coe_prop _)) _
        (Finset.mem_coe.1 (Subtype.coe_prop _)) hadj hu)
  obtain ⟨w⟩ := h.conn.preconnected ⟨a, Finset.mem_coe.2 ha⟩ ⟨x, Finset.mem_coe.2 hx⟩
  exact key _ _ w h0

theorem IsOddComp.subset_of_mem {S c d : Finset V} (hc : IsOddComp G W S c)
    (hd : IsOddComp G W S d) {a : V} (hac : a ∈ c) (had : a ∈ d) : c ⊆ d := fun x hx =>
  hc.induct (p := (· ∈ d)) hac had (fun u _ y hy huy hud =>
    (hd.closed u hud y (hc.sub y hy) huy).resolve_right (hc.disj y hy)) x hx

/-- Two components after the same cut that share a vertex are equal. -/
theorem IsOddComp.eq_of_mem {S c d : Finset V} (hc : IsOddComp G W S c)
    (hd : IsOddComp G W S d) {a : V} (hac : a ∈ c) (had : a ∈ d) : c = d :=
  Finset.Subset.antisymm (hc.subset_of_mem hd hac had) (hd.subset_of_mem hc had hac)

theorem IsOddComp.nonempty {S c : Finset V} (h : IsOddComp G W S c) : c.Nonempty :=
  Finset.card_pos.1 h.odd.pos

/-- Lowering the margin weakens the condition. -/
theorem TutteMargin.mono {e e' : ℝ} (h : TutteMargin G W e) (he : e' ≤ e) : TutteMargin G W e' :=
  fun S C hS hC => (mul_le_mul_of_nonneg_right he (by positivity)).trans (h S C hS hC)

theorem TutteMargin.tutte {e : ℝ} (he : 0 ≤ e) (h : TutteMargin G W e) : Tutte G W := by
  intro S C hS hC
  have h1 := h S C hS hC
  have h2 : 0 ≤ e * ((S.card : ℝ) + ∑ c ∈ C, (c.card : ℝ)) := mul_nonneg he (by positivity)
  exact_mod_cast (by linarith : (C.card : ℝ) ≤ S.card)

theorem IsMatchingOn.inj {m : V → V} (hm : IsMatchingOn G W m) {x y : V} (hx : x ∈ W) (hy : y ∈ W)
    (h : m x = m y) : x = y := by
  rw [← hm.invol x hx, h, hm.invol y hy]

theorem IsMatchingOn.ne {m : V → V} (hm : IsMatchingOn G W m) {x : V} (hx : x ∈ W) : m x ≠ x :=
  fun h => (hm.adj x hx).ne h.symm

/-- A finite set closed under a fixed-point-free involution has even size. -/
theorem even_card_of_involution {c : Finset V} {m : V → V} (hmem : ∀ x ∈ c, m x ∈ c)
    (hne : ∀ x ∈ c, m x ≠ x) (hinv : ∀ x ∈ c, m (m x) = x) : Even c.card := by
  have h : ∑ _x ∈ c, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => m x) (fun _ _ => by decide)
      (fun x hx _ => hne x hx) (fun x hx => hmem x hx) (fun x hx => hinv x hx)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- By parity, an odd component has a vertex whose partner lies in the cut. -/
theorem IsOddComp.exists_matched {S c : Finset V} {m : V → V} (hc : IsOddComp G W S c)
    (hm : IsMatchingOn G W m) : ∃ x ∈ c, m x ∈ S := by
  by_contra hno
  have hmem : ∀ x ∈ c, m x ∈ c := fun x hx =>
    (hc.closed x hx (m x) (hm.mem x (hc.sub x hx)) (hm.adj x (hc.sub x hx))).resolve_right
      (fun h => hno ⟨x, hx, h⟩)
  have := even_card_of_involution hmem (fun x hx => hm.ne (hc.sub x hx))
    (fun x hx => hm.invol x (hc.sub x hx))
  exact (Nat.not_even_iff_odd.2 hc.odd) this

/-- Distinct components use distinct partners in the cut. -/
theorem IsMatchingOn.exists_partners {m : V → V} (hm : IsMatchingOn G W m) {S : Finset V}
    {C : Finset (Finset V)} (hC : ∀ c ∈ C, IsOddComp G W S c) :
    ∃ T ⊆ S, T.card = C.card ∧ ∀ s ∈ T, ∃ c ∈ C, m s ∈ c := by
  classical
  choose f hf using fun c (hc : c ∈ C) => (hC c hc).exists_matched hm
  refine ⟨C.attach.image (fun c => m (f c.1 c.2)), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hs
    exact (hf c.1 c.2).2
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    intro c d hcd
    have hc := hf c.1 c.2
    have hd := hf d.1 d.2
    have h : f c.1 c.2 = f d.1 d.2 :=
      hm.inj ((hC _ c.2).sub _ hc.1) ((hC _ d.2).sub _ hd.1) hcd
    exact Subtype.ext ((hC _ c.2).eq_of_mem (hC _ d.2) hc.1 (h ▸ hd.1))
  · intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨c.1, c.2, ?_⟩
    rw [hm.invol _ ((hC _ c.2).sub _ (hf c.1 c.2).1)]
    exact (hf c.1 c.2).1

/-- A perfect matching forces Tutte's condition. -/
theorem IsMatchingOn.tutte {m : V → V} (hm : IsMatchingOn G W m) : Tutte G W := by
  intro S C _ hC
  obtain ⟨T, hTS, hT, _⟩ := hm.exists_partners hC
  exact hT ▸ Finset.card_le_card hTS

/-- In a tight cut every cut vertex is matched into one of the components. -/
theorem IsMatchingOn.tight {m : V → V} (hm : IsMatchingOn G W m) {S : Finset V}
    {C : Finset (Finset V)} (hC : ∀ c ∈ C, IsOddComp G W S c) (hcard : S.card ≤ C.card) :
    ∀ s ∈ S, ∃ c ∈ C, m s ∈ c := by
  obtain ⟨T, hTS, hT, h⟩ := hm.exists_partners hC
  rw [Finset.eq_of_subset_of_card_le hTS (hT ▸ hcard)] at h
  exact h

/-- Removing whole pairs leaves a matching. -/
theorem IsMatchingOn.diff {m : V → V} (hm : IsMatchingOn G W m) {Q : Set V}
    (hQ : ∀ q ∈ Q, m q ∈ Q) : IsMatchingOn G (W \ Q) m where
  mem x hx := ⟨hm.mem x hx.1, fun h => hx.2 (by have := hQ _ h; rwa [hm.invol x hx.1] at this)⟩
  adj x hx := hm.adj x hx.1
  invol x hx := hm.invol x hx.1

/-- A component left after removing `Q` and `S` is a component after the cut `S ∪ Q`. -/
theorem IsOddComp.of_diff [DecidableEq V] {Q S c : Finset V}
    (h : IsOddComp G (W \ (Q : Set V)) S c) : IsOddComp G W (S ∪ Q) c where
  odd := h.odd
  sub y hy := (h.sub y hy).1
  disj y hy hyS := (Finset.mem_union.1 hyS).elim (h.disj y hy)
    (fun hQ => (h.sub y hy).2 (Finset.mem_coe.2 hQ))
  conn := h.conn
  closed y hy z hz hyz := by
    by_cases hzQ : z ∈ Q
    · exact Or.inr (Finset.mem_union_right _ hzQ)
    · exact (h.closed y hy z ⟨hz, fun h' => hzQ (Finset.mem_coe.1 h')⟩ hyz).imp_right
        (Finset.mem_union_left _)

/-! ### Lemma 3.2(b): a bounded set of pairs -/

/-- **One enlargement in the proof of Lemma 3.2(b).** When `Q` is removed, `S` is a nonempty tight cut: it
leaves exactly `|S|` finite odd components, and `D` consists of all of them. The set `Q'` is `Q` together with
`S` and these components. -/
def IsEnlargement (G : SimpleGraph V) (W : Set V) (Q Q' : Finset V) : Prop :=
  ∃ (S : Finset V) (D : Finset (Finset V)), S.Nonempty ∧ (∀ s ∈ S, s ∈ W \ (Q : Set V)) ∧
    (∀ d, d ∈ D ↔ IsOddComp G (W \ (Q : Set V)) S d) ∧ D.card = S.card ∧
    ∀ y, y ∈ Q' ↔ y ∈ Q ∨ y ∈ S ∨ ∃ d ∈ D, y ∈ d

/-- **A stage of the construction.** The set `Q` consists of whole pairs. It is made of a cut `T` and of
components `C` that this cut leaves in the original graph. The cut contains the pair of `x`, and it has two
vertices more than there are components. -/
structure IsStage (G : SimpleGraph V) (W : Set V) (m : V → V) (x : V) (Q : Finset V) : Prop where
  sub : ∀ q ∈ Q, q ∈ W
  pairs : ∀ q ∈ Q, m q ∈ Q
  cut : ∃ (T : Finset V) (C : Finset (Finset V)), (∀ c ∈ C, IsOddComp G W T c) ∧
    (∀ y, y ∈ Q ↔ y ∈ T ∨ ∃ c ∈ C, y ∈ c) ∧ x ∈ T ∧ m x ∈ T ∧ T.card = C.card + 2

/-- The construction starts with the pair of `x`. -/
theorem IsStage.start [DecidableEq V] {m : V → V} (hm : IsMatchingOn G W m) {x : V} (hx : x ∈ W) :
    IsStage G W m x {x, m x} where
  sub q hq := by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hx
    · rw [Finset.mem_singleton.1 hq]
      exact hm.mem x hx
  pairs q hq := by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.1 hq, hm.invol x hx]
      exact Finset.mem_insert_self _ _
  cut := ⟨{x, m x}, ∅, fun c hc => absurd hc (Finset.notMem_empty c), fun y => by simp,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by
      rw [Finset.card_pair (hm.ne hx).symm, Finset.card_empty]⟩

/-- The test with the cut `T` and the components `C` has surplus two. So the margin bounds the size of `Q`. -/
theorem IsStage.card_le {m : V → V} {x : V} {Q : Finset V} (h : IsStage G W m x Q) {e : ℝ} (he : 0 < e)
    (hT : TutteMargin G W e) : (Q.card : ℝ) ≤ 2 / e := by
  classical
  obtain ⟨T, C, hC, hQ, _, _, hcard⟩ := h.cut
  have h1 := hT T C (fun t ht => h.sub t ((hQ t).2 (Or.inl ht))) hC
  have h2 : (Q.card : ℝ) ≤ T.card + ∑ c ∈ C, (c.card : ℝ) := by
    have h3 : Q ⊆ T ∪ C.biUnion id := fun y hy => by
      simpa only [Finset.mem_union, Finset.mem_biUnion, id] using (hQ y).1 hy
    have h4 : Q.card ≤ T.card + ∑ c ∈ C, c.card := (Finset.card_le_card h3).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast h4
  have h5 : (T.card : ℝ) - C.card = 2 := by
    rw [hcard]
    push_cast
    ring
  rw [h5] at h1
  rw [le_div_iff₀ he, mul_comm]
  exact (mul_le_mul_of_nonneg_left h2 he.le).trans h1

/-- What is left at a stage is matched by the same pairs. -/
theorem IsStage.matching {m : V → V} (hm : IsMatchingOn G W m) {x : V} {Q : Finset V}
    (h : IsStage G W m x Q) : IsMatchingOn G (W \ (Q : Set V)) m :=
  hm.diff fun q hq => Finset.mem_coe.2 (h.pairs q (Finset.mem_coe.1 hq))

/-- **An enlargement leads to the next stage.** The cut `S` is tight, so the partners of its vertices lie in the
new components, and all other vertices of these components are paired internally. The cut `T` grows by `S`. The
old components survive it. A new component has no neighbor in an old one, because the old one was a whole
component after the cut `T` and does not contain the new vertices. -/
theorem IsStage.enlarge {m : V → V} (hm : IsMatchingOn G W m) {x : V} {Q Q' : Finset V}
    (h : IsStage G W m x Q) (hE : IsEnlargement G W Q Q') : IsStage G W m x Q' := by
  classical
  have hmQ := h.matching hm
  obtain ⟨T, C, hC, hQ, hxT, hmT, hcard⟩ := h.cut
  obtain ⟨S, D, _, hS, hD, hDS, hQ'⟩ := hE
  have hDd : ∀ d ∈ D, IsOddComp G (W \ (Q : Set V)) S d := fun d hd => (hD d).1 hd
  have hTQ : ∀ t ∈ T, t ∈ Q := fun t ht => (hQ t).2 (Or.inl ht)
  have hCQ : ∀ c ∈ C, ∀ y ∈ c, y ∈ Q := fun c hc y hy => (hQ y).2 (Or.inr ⟨c, hc, hy⟩)
  refine ⟨fun q hq => ?_, fun q hq => ?_, T ∪ S, C ∪ D, fun c hc => ?_, fun y => ?_,
    Finset.mem_union_left _ hxT, Finset.mem_union_left _ hmT, ?_⟩
  · rcases (hQ' q).1 hq with hq | hq | ⟨d, hd, hq⟩
    · exact h.sub q hq
    · exact (hS q hq).1
    · exact ((hDd d hd).sub q hq).1
  · rcases (hQ' q).1 hq with hq | hq | ⟨d, hd, hq⟩
    · exact (hQ' _).2 (Or.inl (h.pairs q hq))
    · obtain ⟨d, hd, h1⟩ := hmQ.tight hDd hDS.ge q hq
      exact (hQ' _).2 (Or.inr (Or.inr ⟨d, hd, h1⟩))
    · have hqW := (hDd d hd).sub q hq
      rcases (hDd d hd).closed q hq (m q) (hmQ.mem q hqW) (hmQ.adj q hqW) with h1 | h1
      · exact (hQ' _).2 (Or.inr (Or.inr ⟨d, hd, h1⟩))
      · exact (hQ' _).2 (Or.inr (Or.inl h1))
  · rcases Finset.mem_union.1 hc with hc | hc
    · have h1 := hC c hc
      refine ⟨h1.odd, h1.sub, fun y hy hyS => ?_, h1.conn, fun y hy z hz hyz =>
        (h1.closed y hy z hz hyz).imp_right (Finset.mem_union_left _)⟩
      exact (Finset.mem_union.1 hyS).elim (h1.disj y hy)
        fun hyS => (hS y hyS).2 (Finset.mem_coe.2 (hCQ c hc y hy))
    · have h1 := hDd c hc
      refine ⟨h1.odd, fun y hy => (h1.sub y hy).1, fun y hy hyS => ?_, h1.conn,
        fun y hy z hz hyz => ?_⟩
      · exact (Finset.mem_union.1 hyS).elim
          (fun hyT => (h1.sub y hy).2 (Finset.mem_coe.2 (hTQ y hyT))) (h1.disj y hy)
      · by_cases hzQ : z ∈ Q
        · rcases (hQ z).1 hzQ with hzT | ⟨c', hc', hzc'⟩
          · exact Or.inr (Finset.mem_union_left _ hzT)
          · exfalso
            rcases (hC c' hc').closed z hzc' y (h1.sub y hy).1 hyz.symm with h' | h'
            · exact (h1.sub y hy).2 (Finset.mem_coe.2 (hCQ c' hc' y h'))
            · exact (h1.sub y hy).2 (Finset.mem_coe.2 (hTQ y h'))
        · exact (h1.closed y hy z ⟨hz, fun h' => hzQ (Finset.mem_coe.1 h')⟩ hyz).imp_right
            (Finset.mem_union_right _)
  · rw [hQ', hQ]
    simp only [Finset.mem_union, or_and_right, exists_or]
    exact or_or_or_comm
  · have h1 : Disjoint T S := Finset.disjoint_left.2 fun y hyT hyS =>
      (hS y hyS).2 (Finset.mem_coe.2 (hTQ y hyT))
    have h2 : Disjoint C D := Finset.disjoint_left.2 fun c hc hd => by
      obtain ⟨y, hy⟩ := (hC c hc).nonempty
      exact ((hDd c hd).sub y hy).2 (Finset.mem_coe.2 (hCQ c hc y hy))
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2]
    omega

/-- Every enlargement strictly increases the size. -/
theorem IsEnlargement.card_lt {Q Q' : Finset V} (h : IsEnlargement G W Q Q') : Q.card < Q'.card := by
  obtain ⟨S, D, ⟨s, hs⟩, hS, _, _, hQ'⟩ := h
  refine Finset.card_lt_card ⟨fun q hq => (hQ' q).2 (Or.inl hq), fun hsub => ?_⟩
  exact (hS s hs).2 (Finset.mem_coe.2 (hsub ((hQ' s).2 (Or.inr (Or.inl hs)))))

/-- **The construction stops.** Start with the pair of `x` and enlarge as long as this is possible. Since no
stage has more than `2 / e` vertices, we reach a set `Q` that cannot be enlarged. -/
theorem exists_final_stage [DecidableEq V] {e : ℝ} (he : 0 < e) (hT : TutteMargin G W e) {m : V → V}
    (hm : IsMatchingOn G W m) {x : V} (hx : x ∈ W) :
    ∃ Q, Relation.ReflTransGen (IsEnlargement G W) {x, m x} Q ∧ (∀ Q', ¬IsEnlargement G W Q Q') ∧
      IsStage G W m x Q := by
  have key : ∀ (n : ℕ) (Q : Finset V), ⌊2 / e⌋₊ ≤ Q.card + n → IsStage G W m x Q →
      ∃ Q₁, Relation.ReflTransGen (IsEnlargement G W) Q Q₁ ∧ (∀ Q', ¬IsEnlargement G W Q₁ Q') ∧
        IsStage G W m x Q₁ := by
    intro n
    induction n with
    | zero =>
      intro Q hn hQ
      refine ⟨Q, .refl, fun Q' hE => ?_, hQ⟩
      have h1 := hE.card_lt
      have h2 := Nat.le_floor ((hQ.enlarge hm hE).card_le he hT)
      omega
    | succ n ih =>
      intro Q hn hQ
      by_cases hstop : ∀ Q', ¬IsEnlargement G W Q Q'
      · exact ⟨Q, .refl, hstop, hQ⟩
      · push Not at hstop
        obtain ⟨Q', hE⟩ := hstop
        have h1 := hE.card_lt
        obtain ⟨Q₁, h2, h3⟩ := ih Q' (by omega) (hQ.enlarge hm hE)
        exact ⟨Q₁, .head hE h2, h3⟩
  exact key ⌊2 / e⌋₊ _ (Nat.le_add_left _ _) (.start hm hx)

/-- **The stopping rule.** If `Q` cannot be enlarged, a nonempty cut leaves fewer odd components than it has
vertices. By the matching there are at most `|S|`. If `D` had `|S|` members, it would contain all of them, and the
cut would be tight. -/
theorem IsStage.card_lt_of_stop {m : V → V} (hm : IsMatchingOn G W m) {x : V} {Q : Finset V}
    (h : IsStage G W m x Q) (hstop : ∀ Q', ¬IsEnlargement G W Q Q') {S : Finset V}
    {D : Finset (Finset V)} (hS0 : S.Nonempty) (hS : ∀ s ∈ S, s ∈ W \ (Q : Set V))
    (hD : ∀ d ∈ D, IsOddComp G (W \ (Q : Set V)) S d) : D.card < S.card := by
  classical
  have hTutte := (h.matching hm).tutte
  refine lt_of_le_of_ne (hTutte S D hS hD) fun heq => ?_
  refine hstop (Q ∪ S ∪ D.biUnion id) ⟨S, D, hS0, hS, fun d => ⟨hD d, fun hd => ?_⟩, heq,
    fun y => by simp⟩
  by_contra hdD
  have h1 := hTutte S (insert d D) hS fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    exacts [hd, hD c hc]
  rw [Finset.card_insert_of_notMem hdD] at h1
  omega

/-- **The margin of the remaining graph.** Cut `S ∪ Q` in the original graph. With `b ≥ 1` for the surplus of the
test `S, D` this gives `e (|Q| + |F|) ≤ |Q| + b ≤ (1 + |Q|) b`. -/
theorem IsStage.margin {m : V → V} (hm : IsMatchingOn G W m) {x : V} {Q : Finset V}
    (h : IsStage G W m x Q) (hstop : ∀ Q', ¬IsEnlargement G W Q Q') {e : ℝ} (he : 0 < e)
    (hT : TutteMargin G W e) : TutteMargin G (W \ (Q : Set V)) (e / (1 + Q.card)) := by
  classical
  intro S D hS hD
  have hq0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · -- the remaining graph is matched, so the empty cut leaves no odd component
    have h0 : D = ∅ := by
      have := (h.matching hm).tutte ∅ D (by simp) hD
      simpa using this
    subst h0
    simp
  · have hb : (D.card : ℝ) + 1 ≤ S.card := by
      exact_mod_cast h.card_lt_of_stop hm hstop hSne hS hD
    have h1 := hT (S ∪ Q) D
      (fun y hy => (Finset.mem_union.1 hy).elim (fun h' => (hS y h').1) (h.sub y))
      (fun d hd => (hD d hd).of_diff)
    have hdisj : Disjoint S Q := Finset.disjoint_left.2 fun y hyS hyQ =>
      (hS y hyS).2 (Finset.mem_coe.2 hyQ)
    rw [Finset.card_union_of_disjoint hdisj] at h1
    push_cast at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg he.le hq0, mul_nonneg hq0 (sub_nonneg.2 hb)]

/-- **Lemma 3.2(b).** A bounded set of whole pairs around `x` whose removal keeps a margin. -/
theorem exists_bounded_pairs {e : ℝ} (he : 0 < e) (hT : TutteMargin G W e) {m : V → V}
    (hm : IsMatchingOn G W m) {x : V} (hx : x ∈ W) :
    ∃ Q : Finset V, x ∈ Q ∧ (∀ q ∈ Q, q ∈ W) ∧ (∀ q ∈ Q, m q ∈ Q) ∧ (Q.card : ℝ) ≤ 2 / e ∧
      TutteMargin G (W \ (Q : Set V)) (e / (1 + Q.card)) := by
  classical
  obtain ⟨Q, _, hstop, hQ⟩ := exists_final_stage he hT hm hx
  obtain ⟨T, C, _, h1, hxT, _⟩ := hQ.cut
  exact ⟨Q, (h1 x).2 (Or.inl hxT), hQ.sub, hQ.pairs, hQ.card_le he hT, hQ.margin hm hstop he hT⟩

/-! ### Lemma 3.2(a): alternating rays -/

/-- The computation behind Lemma 3.2(a): an alternating walk cannot fold back on itself. -/
theorem no_fold {m m' : V → V} {v : V} (hm : IsMatchingOn G W m)
    (hm' : IsMatchingOn G (W \ {v}) m') {x : ℕ → V} (xs : ∀ n, x (n + 1) = m' (m (x n))) {n : ℕ}
    (hx : ∀ j ≤ n, x j ∈ W) (hy : ∀ j < n, m (x j) ≠ v) :
    ∀ d i, i + d ≤ n → m (x (i + d)) ≠ x i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi h
    have hmem : ∀ j < n, m (x j) ∈ W \ {v} := fun j hj =>
      ⟨hm.mem _ (hx j hj.le), hy j hj⟩
    have hback : x (i + d) = m (x i) := by rw [← h, hm.invol _ (hx _ hi)]
    match d, ih, hi, h, hback with
    | 0, _, hi, h, _ => exact hm.ne (hx i hi) h
    | 1, _, hi, _, hback =>
      rw [xs] at hback
      exact hm'.ne (hmem i (by omega)) hback
    | d + 2, ih, hi, _, hback =>
      have h1 : m' (m (x (i + (d + 1)))) = m (x i) := by rw [← xs]; exact hback
      have h2 : m (x (i + (d + 1))) = x (i + 1) := by
        rw [xs, ← h1, hm'.invol _ (hmem _ (by omega))]
      refine ih d (by omega) (i + 1) (by omega) ?_
      rw [show i + 1 + d = i + (d + 1) by omega]
      exact h2

/-- **Lemma 3.2(a).** If `W` minus `v` still has a perfect matching `m'`, then alternating between
`m` and `m'` gives a path from `v` that never repeats a vertex. -/
theorem exists_ray {m m' : V → V} {v : V} (hm : IsMatchingOn G W m) (hv : v ∈ W)
    (hm' : IsMatchingOn G (W \ {v}) m') :
    ∃ ρ : ℕ → V, ρ 0 = v ∧ Function.Injective ρ ∧ (∀ j, ρ (2 * j + 1) = m (ρ (2 * j))) ∧
      (∀ n, ρ n ∈ W) ∧ ∀ n, G.Adj (ρ n) (ρ (n + 1)) := by
  let x : ℕ → V := fun n => Nat.rec v (fun _ a => m' (m a)) n
  have x0 : x 0 = v := rfl
  have xs : ∀ n, x (n + 1) = m' (m (x n)) := fun _ => rfl
  have key : ∀ n, x n ∈ W ∧ m (x n) ≠ v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hxn : ∀ j ≤ n, x j ∈ W := by
        intro j hj
        rcases j with _ | j
        · exact hv
        · have h := ih j (by omega)
          exact (hm'.mem (m (x j)) ⟨hm.mem _ h.1, h.2⟩).1
      refine ⟨hxn n le_rfl, fun hc => ?_⟩
      exact no_fold hm hm' xs hxn (fun j hj => (ih j hj).2) n 0 (by omega) (by rw [Nat.zero_add]; exact hc)
  have hxW : ∀ n, x n ∈ W := fun n => (key n).1
  have hyW : ∀ n, m (x n) ∈ W \ {v} := fun n => ⟨hm.mem _ (hxW n), (key n).2⟩
  have hxy : ∀ i j, x i ≠ m (x j) := by
    intro i j h
    rcases le_total i j with hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact no_fold hm hm' xs (fun j _ => hxW j) (fun j _ => (key j).2) d i le_rfl h.symm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      refine no_fold hm hm' xs (fun j _ => hxW j) (fun j _ => (key j).2) d j le_rfl ?_
      rw [h, hm.invol _ (hxW j)]
  have hxx : ∀ i d, x i ≠ x (i + d + 1) := by
    intro i
    induction i with
    | zero =>
      intro d h
      have h1 : x (0 + d + 1) ∈ W \ {v} := by rw [xs]; exact hm'.mem _ (hyW _)
      exact h1.2 (by rw [← h]; rfl)
    | succ i ih =>
      intro d h
      refine ih d (hm.inj (hxW i) (hxW (i + d + 1)) (hm'.inj (hyW i) (hyW (i + d + 1)) ?_))
      change x (i + 1) = x (i + d + 1 + 1)
      rw [h, show i + 1 + d + 1 = i + d + 1 + 1 by omega]
  have hxinj : ∀ i j, x i = x j → i = j := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact absurd h (hxx i d)
    · exact hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact absurd h.symm (hxx j d)
  let ρ : ℕ → V := fun n => if n % 2 = 0 then x (n / 2) else m (x (n / 2))
  have e0 : ∀ j, ρ (2 * j) = x j := fun j => by simp [ρ]
  have e1 : ∀ j, ρ (2 * j + 1) = m (x j) := fun j => by
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp [ρ, h1, h2]
  refine ⟨ρ, e0 0, ?_, fun j => by rw [e1, e0], ?_, ?_⟩
  · intro a b hab
    obtain ⟨i, rfl | rfl⟩ := a.even_or_odd' <;> obtain ⟨j, rfl | rfl⟩ := b.even_or_odd'
    · rw [e0, e0] at hab; rw [hxinj i j hab]
    · rw [e0, e1] at hab; exact absurd hab (hxy i j)
    · rw [e0, e1] at hab; exact absurd hab.symm (hxy j i)
    · rw [e1, e1] at hab; rw [hxinj i j (hm.inj (hxW i) (hxW j) hab)]
  · intro n
    obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
    · rw [e0]; exact hxW j
    · rw [e1]; exact (hyW j).1
  · intro n
    obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
    · rw [e0, e1]; exact hm.adj _ (hxW j)
    · rw [e1, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, e0, xs]
      exact hm'.adj _ (hyW j)

end Paper1
