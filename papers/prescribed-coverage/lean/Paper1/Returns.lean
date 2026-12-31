import Paper1.TheoremC
import Mathlib.Tactic.NormNum.BigOperators

/-!
# Paper 1: when the return bound is automatic (end of Section 6.4)

Theorem C(c) asks for a bound on the number of returns near each point of `K_j`. The end of Section 6.4
gives three cases. The case of a clopen set `K_j` is `return_bound_of_clopen`. This file has the other two:
words that fix a point also fix a neighborhood, and labels given by group moves with small stabilizers.
It also has the choice `t_j = C j²` for bounded `m_j`.
-/

namespace Paper1

open Topology

section Words

variable {V σ : Type*} [TopologicalSpace V] (L : Labels V σ)

/-- The points at which a word of signed labels is present. The first letter of the list acts first. -/
def wordDom : List σ → Set V
  | [] => Set.univ
  | s :: w => L.dom s ∩ L.act s ⁻¹' wordDom w

/-- The action of a word of signed labels. -/
def wordAct : List σ → V → V
  | [] => id
  | s :: w => fun x => wordAct w (L.act s x)

variable {L}

theorem isClopen_wordDom (w : List σ) : IsClopen (wordDom L w) := by
  induction w with
  | nil => exact isClopen_univ
  | cons s w ih => exact L.isClopen_preimage s ih

theorem continuousAt_wordAct {w : List σ} : ∀ {x : V}, x ∈ wordDom L w →
    ContinuousAt (wordAct L w) x := by
  induction w with
  | nil => exact fun _ => continuousAt_id
  | cons s w ih =>
    intro x hx
    have h1 : ContinuousAt (L.act s) x := (L.cont s).continuousAt ((L.isClopen_dom s).2.mem_nhds hx.1)
    exact ContinuousAt.comp (f := L.act s) (g := wordAct L w) (ih hx.2) h1

theorem mem_wordDom_append {w : List σ} {t : σ} : ∀ {x : V}, x ∈ wordDom L w →
    wordAct L w x ∈ L.dom t → x ∈ wordDom L (w ++ [t]) ∧
      wordAct L (w ++ [t]) x = L.act t (wordAct L w x) := by
  induction w with
  | nil => exact fun _ ht => ⟨⟨ht, Set.mem_univ _⟩, rfl⟩
  | cons s w ih =>
    intro x hx ht
    obtain ⟨h1, h2⟩ := ih hx.2 ht
    exact ⟨⟨hx.1, h1⟩, h2⟩

/-- Points at distance at most `n` are joined by a word of length at most `n`. -/
theorem exists_word {y : V} {n : ℕ} : ∀ {z : V}, z ∈ ball L.graph Set.univ {y} n →
    ∃ w : List σ, w.length ≤ n ∧ y ∈ wordDom L w ∧ wordAct L w y = z := by
  induction n with
  | zero =>
    intro z hz
    have hz : z = y := hz
    exact ⟨[], le_rfl, Set.mem_univ y, hz.symm⟩
  | succ n ih =>
    rintro z (hz | ⟨_, u, hu, t, ht, rfl⟩)
    · obtain ⟨w, h1, h2⟩ := ih hz
      exact ⟨w, h1.trans (Nat.le_succ n), h2⟩
    · obtain ⟨w, h1, h2, rfl⟩ := ih hu
      obtain ⟨h3, h4⟩ := mem_wordDom_append h2 ht
      refine ⟨w ++ [t], ?_, h3, h4⟩
      rw [List.length_append, List.length_singleton]
      exact Nat.succ_le_succ h1

/-- Near `x` only finitely many words of these lengths are available, and they are available at `x`. -/
theorem finite_words (n : ℕ) : ∀ x : V, ∃ F : Set (List σ), F.Finite ∧
    ∀ᶠ y in 𝓝 x, ∀ w : List σ, w.length ≤ n → y ∈ wordDom L w → w ∈ F ∧ x ∈ wordDom L w := by
  induction n with
  | zero =>
    refine fun x => ⟨{[]}, Set.finite_singleton _, Filter.Eventually.of_forall fun y w hw _ => ?_⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    exact ⟨rfl, Set.mem_univ x⟩
  | succ n ih =>
    intro x
    choose F hF hFx using ih
    have h1 : ∀ᶠ y in 𝓝 x, ∀ s ∈ {s | x ∈ L.dom s}, ∀ w : List σ, w.length ≤ n →
        L.act s y ∈ wordDom L w → w ∈ F (L.act s x) ∧ L.act s x ∈ wordDom L w :=
      (Filter.eventually_all_finite (L.finite x)).2 fun s hs =>
        ((L.cont s).continuousAt ((L.isClopen_dom s).2.mem_nhds hs)).eventually (hFx (L.act s x))
    refine ⟨{[]} ∪ ⋃ s ∈ {s | x ∈ L.dom s}, (fun w => s :: w) '' F (L.act s x), ?_, ?_⟩
    · exact (Set.finite_singleton _).union
        ((L.finite x).biUnion fun s _ => (hF (L.act s x)).image _)
    · filter_upwards [h1, L.locConst x] with y hy hy' w hw hyw
      cases w with
      | nil => exact ⟨Or.inl rfl, Set.mem_univ x⟩
      | cons s w =>
        have h2 : x ∈ L.dom s := (hy' s).1 hyw.1
        obtain ⟨h3, h4⟩ := hy s h2 w (Nat.le_of_succ_le_succ hw) hyw.2
        exact ⟨Or.inr (Set.mem_iUnion₂.2 ⟨s, h2, w, h3, rfl⟩), h2, h4⟩

/-- **The return bound from finitely many local maps.** Suppose that every word of length at most `n` that
fixes `x` agrees near `x` with one of the maps `φ i`, `i ∈ F`. Then a clopen neighborhood of `x` has the
return bound with `m = |F|`. -/
theorem return_bound_of_maps [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {x : V} {n : ℕ} {κ : Type*} (F : Finset κ) (φ : κ → V → V)
    (h : ∀ w : List σ, w.length ≤ n → x ∈ wordDom L w → wordAct L w x = x →
      ∃ i ∈ F, ∀ᶠ y in 𝓝 x, wordAct L w y = φ i y) :
    ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | L.graph.edist y z ≤ (n : ℕ∞)}).encard ≤ F.card := by
  classical
  obtain ⟨W, hW, hWx⟩ := finite_words (L := L) n x
  -- for each word: it moves a neighborhood off itself, or it acts there as one of the maps
  have key : ∀ w : List σ, ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ (w.length ≤ n → x ∈ wordDom L w →
      ∀ y ∈ O, wordAct L w y ∈ O → ∃ i ∈ F, wordAct L w y = φ i y) := by
    intro w
    by_cases hw : w.length ≤ n ∧ x ∈ wordDom L w
    · obtain ⟨hn, hxw⟩ := hw
      by_cases hfix : wordAct L w x = x
      · obtain ⟨i, hi, hφ⟩ := h w hn hxw hfix
        obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hφ
        exact ⟨O, hOo, hxO, fun _ _ y hy _ => ⟨i, hi, hO y hy⟩⟩
      · obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation (Ne.symm hfix)
        have h1 : ∀ᶠ y in 𝓝 x, y ∈ A ∧ wordAct L w y ∈ B := by
          filter_upwards [hA.mem_nhds hxA, continuousAt_wordAct hxw (hB.mem_nhds hxB)] with y h2 h3
          exact ⟨h2, h3⟩
        obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 h1
        exact ⟨O, hOo, hxO, fun _ _ y hy hyO =>
          absurd (hO y hy).2 (Set.disjoint_left.1 hAB (hO _ hyO).1)⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose O hOo hxO hO using key
  have h1 : ∀ᶠ y in 𝓝 x, (∀ w : List σ, w.length ≤ n → y ∈ wordDom L w → w ∈ W ∧ x ∈ wordDom L w) ∧
      ∀ w ∈ W, y ∈ O w :=
    hWx.and ((Filter.eventually_all_finite hW).2 fun w _ => (hOo w).mem_nhds (hxO w))
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 h1
  obtain ⟨Q, hQ, hxQ, hQN⟩ := hbase x N hNo hxN
  refine ⟨Q, hQ, hxQ, fun y hy => ?_⟩
  have h2 : Q ∩ {z | L.graph.edist y z ≤ (n : ℕ∞)} ⊆ ((F.image fun i => φ i y : Finset V) : Set V) := by
    rintro z ⟨hzQ, hz⟩
    obtain ⟨w, hw, hyw, rfl⟩ := exists_word (mem_ball_univ_iff.2 hz)
    obtain ⟨h3, h4⟩ := hN y (hQN hy)
    obtain ⟨hwW, hxw⟩ := h3 w hw hyw
    obtain ⟨i, hi, h5⟩ := hO w hw hxw y (h4 w hwW) ((hN _ (hQN hzQ)).2 w hwW)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, h5.symm⟩)
  refine (Set.encard_le_encard h2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le

end Words

section Statements

variable {V ι : Type*} [TopologicalSpace V] [T2Space V]

/-- **Words that fix a point fix a neighborhood** (end of Section 6.4). If every word of length at most `n`
that fixes `x` also fixes a neighborhood of `x`, then the return bound at `x` holds with `m = 1`. -/
theorem return_bound_of_fixing
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {x : V} {n : ℕ} (hfix : ∀ w : List (ι × Bool), w.length ≤ n →
      x ∈ wordDom (signed h hne hLS) w → wordAct (signed h hne hLS) w x = x →
        ∀ᶠ y in 𝓝 x, wordAct (signed h hne hLS) w y = y) :
    ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ (n : ℕ∞)}).encard ≤ ((1 : ℕ) : ℕ∞) := by
  have h1 := return_bound_of_maps (L := signed h hne hLS) (x := x) (n := n)
    (fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩)
    (Finset.univ : Finset Unit) (fun _ y => y)
    fun w hw hxw hwx => ⟨(), Finset.mem_univ _, hfix w hw hxw hwx⟩
  rwa [signed_graph h hne hLS, Finset.card_univ, Fintype.card_unit] at h1

/-- **Labels given by group moves** (end of Section 6.4). If the stabilizer of `x` has at most `m` elements,
then the return bound at `x` holds with this `m`, for every distance `n`. -/
theorem return_bound_of_stabilizer {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (γ : ι → Γ) (hγ : ∀ i, ∀ x ∈ (h i).source, h i x = γ i • x) {x : V} {m : ℕ}
    (hm : {g : Γ | g • x = x}.encard ≤ m) (n : ℕ) :
    ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ (n : ℕ∞)}).encard ≤ m := by
  -- a word acts as one group element at all points where it is present
  have h1 : ∀ w : List (ι × Bool), ∃ g : Γ, ∀ y ∈ wordDom (signed h hne hLS) w,
      wordAct (signed h hne hLS) w y = g • y := by
    intro w
    induction w with
    | nil => exact ⟨1, fun y _ => (one_smul Γ y).symm⟩
    | cons s w ih =>
      obtain ⟨g, hg⟩ := ih
      have h2 : ∃ u : Γ, ∀ y ∈ (signed h hne hLS).dom s, (signed h hne hLS).act s y = u • y := by
        obtain ⟨i, _ | _⟩ := s
        · refine ⟨(γ i)⁻¹, fun y hy => ?_⟩
          have hy : y ∈ (h i).target := hy
          have h3 := hγ i _ ((h i).toPartialEquiv.map_target hy)
          have h4 : h i ((h i).symm y) = y := (h i).toPartialEquiv.right_inv hy
          change (h i).symm y = (γ i)⁻¹ • y
          rw [eq_inv_smul_iff]
          exact h3.symm.trans h4
        · exact ⟨γ i, fun y hy => hγ i y hy⟩
      obtain ⟨u, hu⟩ := h2
      refine ⟨g * u, fun y hy => ?_⟩
      change wordAct (signed h hne hLS) w ((signed h hne hLS).act s y) = (g * u) • y
      rw [hg _ hy.2, hu y hy.1, mul_smul]
  have hfin : {g : Γ | g • x = x}.Finite :=
    Set.finite_of_encard_le_coe hm
  have h2 := return_bound_of_maps (L := signed h hne hLS) (x := x) (n := n)
    (fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩)
    hfin.toFinset (fun g y => g • y) fun w _ hxw hwx => by
      obtain ⟨g, hg⟩ := h1 w
      refine ⟨g, hfin.mem_toFinset.2 ((hg x hxw).symm.trans hwx), ?_⟩
      filter_upwards [(isClopen_wordDom w).2.mem_nhds hxw] with y hy
      exact hg y hy
  rw [signed_graph h hne hLS] at h2
  obtain ⟨Q, hQ, hxQ, h3⟩ := h2
  refine ⟨Q, hQ, hxQ, fun y hy => (h3 y hy).trans ?_⟩
  rwa [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]

/-- In particular, if no group element except the identity fixes `x`, then the return bound at `x` holds with
`m = 1`, for every distance `n`. -/
theorem return_bound_of_free {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (γ : ι → Γ) (hγ : ∀ i, ∀ x ∈ (h i).source, h i x = γ i • x) {x : V}
    (hx : ∀ g : Γ, g • x = x → g = 1) (n : ℕ) :
    ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ (n : ℕ∞)}).encard ≤ ((1 : ℕ) : ℕ∞) := by
  refine return_bound_of_stabilizer hbase h hne hLS γ hγ ?_ n
  have h1 : {g : Γ | g • x = x} ⊆ {1} := fun g hg => hx g hg
  refine (Set.encard_le_encard h1).trans ?_
  rw [Set.encard_singleton]
  simp

end Statements

/-! ### Quadratic cutoffs -/

/-- `1 + 1/4 + ⋯ + 1/n² ≤ 2`, by comparing the terms for `j ≥ 2` with `1/(j-1) - 1/j`. -/
theorem sum_inv_sq_le (n : ℕ) : ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  cases n with
  | zero => norm_num
  | succ n =>
    have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [key n]

/-- **The choice `t_j = C j²`** (end of Section 6.4). If all `m j` are at most `m₀` and `4 m₀ / C < e`, then
the sum of the losses `2 m_j / t_j` is less than `e`. -/
theorem quadratic_cutoffs {e : ℝ} {C m₀ : ℕ} (m : ℕ → ℕ) (hC : 0 < C) (hm : ∀ j, m (j + 1) ≤ m₀)
    (he : 4 * (m₀ : ℝ) / C < e) :
    (Summable fun j : ℕ => 2 * (m (j + 1) : ℝ) / ((C * (j + 1) ^ 2 : ℕ) : ℝ)) ∧
      ∑' j : ℕ, 2 * (m (j + 1) : ℝ) / ((C * (j + 1) ^ 2 : ℕ) : ℝ) < e := by
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have h0 : ∀ j : ℕ, 0 ≤ 2 * (m (j + 1) : ℝ) / ((C * (j + 1) ^ 2 : ℕ) : ℝ) := fun j => by positivity
  have h1 : ∀ n, ∑ j ∈ Finset.range n, 2 * (m (j + 1) : ℝ) / ((C * (j + 1) ^ 2 : ℕ) : ℝ) ≤
      4 * (m₀ : ℝ) / C := by
    intro n
    calc ∑ j ∈ Finset.range n, 2 * (m (j + 1) : ℝ) / ((C * (j + 1) ^ 2 : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range n, 2 * (m₀ : ℝ) / C * (1 / ((j : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : (m (j + 1) : ℝ) ≤ m₀ := by exact_mod_cast hm j
          push_cast
          rw [div_mul_div_comm, mul_one]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (m₀ : ℝ) / C * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (m₀ : ℝ) / C * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) (by positivity)
      _ = 4 * (m₀ : ℝ) / C := by ring
  exact ⟨summable_of_sum_range_le h0 h1, (Real.tsum_le_of_sum_range_le h0 h1).trans_lt he⟩

/-- The cutoffs `t_0` and `t_j = C j²` for `j ≥ 1`. -/
def quadratic (t₀ C : ℕ) : ℕ → ℕ
  | 0 => t₀
  | j + 1 => C * (j + 1) ^ 2

theorem quadratic_mono {t₀ C : ℕ} (hC : t₀ ≤ C) (j : ℕ) : quadratic t₀ C j ≤ quadratic t₀ C (j + 1) := by
  cases j with
  | zero => simpa [quadratic] using hC
  | succ j => exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_succ _) 2)

/-- **Theorem C(c) with `t_j = C j²`** (end of Section 6.4). The `m j` are bounded by `m₀`, and `C ≥ t₀` is
so large that `4 m₀ / C < e`. The sets `K j` are closed, with distinct points at distance greater than
`2 C j²`. -/
theorem theoremC_c_quadratic {V ι : Type*} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} {t₀ C m₀ : ℕ} (ht₀ : 1 ≤ t₀) (hT : T (labelGraph h) e t₀) (hC : t₀ ≤ C)
    (he : 4 * (m₀ : ℝ) / C < e) (m : ℕ → ℕ) (hm1 : ∀ j, 1 ≤ m (j + 1)) (hm : ∀ j, m (j + 1) ≤ m₀)
    (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      ((2 * (C * (j + 1) ^ 2) : ℕ) : ℕ∞) < (labelGraph h).edist x y)
    (hret : ∀ j, ∀ x ∈ K (j + 1), ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ ((2 * (C * (j + 1) ^ 2) : ℕ) : ℕ∞)}).encard ≤
        m (j + 1)) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  obtain ⟨h1, h2⟩ := quadratic_cutoffs (e := e) m (ht₀.trans hC) hm he
  exact theoremC_c hbase h hne hLS (quadratic t₀ C) m ht₀ hT (quadratic_mono hC) hm1 h1 h2 K hK hsep hret

end Paper1
