import Paper1.Schreier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Paper 1: the example at the end of Section 8.5

A free action by homeomorphisms on a countable regular Hausdorff space, in which no clopen set
contains exactly one end of every edge `{x, a • x}`. `example85` collects the statements. Before it, `triangle85`
shows that the graph of the generators can contain a triangle, and `isAcyclic_freeGenerators` that for the free
generators and their inverses it is a forest.
-/

namespace Paper1

open Topology

variable {Γ : Type*} [Group Γ]

/-! ### The two graphs -/

/-- **A triangle** (end of Section 8.5). If `a`, `b` and `a * b` are among the generators, then the vertices `1`, `b` and
`a * b` are joined to each other. -/
theorem triangle85 {S : Finset Γ} (h1 : (1 : Γ) ∉ S) {a b : Γ} (ha : a ∈ S) (hb : b ∈ S) (hab : a * b ∈ S) :
    (generatorGraph Γ S).Adj 1 b ∧ (generatorGraph Γ S).Adj b (a * b) ∧ (generatorGraph Γ S).Adj 1 (a * b) := by
  have h : ∀ s ∈ S, ∀ x : Γ, (generatorGraph Γ S).Adj x (s * x) := fun s hs x =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => h1 (right_eq_mul.1 e ▸ hs), Or.inl ⟨s, hs, rfl⟩⟩
  refine ⟨?_, h a ha b, ?_⟩
  · simpa only [mul_one] using h b hb 1
  · simpa only [mul_one] using h (a * b) hab 1

/-- The free generators `a = of true` and `b = of false` and their inverses. -/
def freeGenerators : Finset (FreeGroup Bool) :=
  {FreeGroup.of true, (FreeGroup.of true)⁻¹, FreeGroup.of false, (FreeGroup.of false)⁻¹}

/-- The members of `freeGenerators` are the words with one letter. -/
theorem mem_freeGenerators {g : FreeGroup Bool} : g ∈ freeGenerators ↔ ∃ l, g = FreeGroup.mk [l] := by
  have h1 : ∀ i : Bool, FreeGroup.mk [(i, true)] = FreeGroup.of i := fun _ => rfl
  have h2 : ∀ i : Bool, FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := fun _ => rfl
  simp only [freeGenerators, Finset.mem_insert, Finset.mem_singleton, Prod.exists, Bool.exists_bool, h1, h2]
  tauto

/-- A walk that never reverses an edge is given by a reduced word. The word leads from the last vertex to the first
one, and its first letter belongs to the first edge. -/
theorem exists_reduced_word {X : Type*} [MulAction (FreeGroup Bool) X] :
    ∀ {x y : X} (p : (generatorGraph X freeGenerators).Walk x y), p.edges.IsChain (· ≠ ·) →
      ∃ w : List (Bool × Bool), w.length = p.length ∧ FreeGroup.IsReduced w ∧ FreeGroup.mk w • y = x ∧
        ∀ l ∈ w.head?, ∃ e ∈ p.edges.head?, e = s(x, (FreeGroup.mk [l])⁻¹ • x)
  | _, y, .nil, _ => ⟨[], rfl, FreeGroup.IsReduced.nil, one_smul _ y, by simp⟩
  | x, y, .cons (v := z) hadj p, hc => by
    rw [SimpleGraph.Walk.edges_cons, List.isChain_cons] at hc
    obtain ⟨w, hw, hred, hy, hhead⟩ := exists_reduced_word p hc.2
    -- the letter of the first edge
    obtain ⟨l, hl⟩ : ∃ l, FreeGroup.mk [l] • z = x := by
      obtain ⟨_, ⟨s, hs, h⟩ | ⟨s, hs, h⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      · obtain ⟨⟨i, b⟩, rfl⟩ := mem_freeGenerators.1 hs
        refine ⟨(i, !b), ?_⟩
        rw [← h, show FreeGroup.mk [(i, !b)] = (FreeGroup.mk [(i, b)])⁻¹ from rfl, inv_smul_smul]
      · obtain ⟨l, rfl⟩ := mem_freeGenerators.1 hs
        exact ⟨l, h⟩
    refine ⟨l :: w, by simp [hw], List.isChain_cons.2 ⟨fun m hm h1 => ?_, hred⟩, ?_, ?_⟩
    · -- the next letter does not cancel `l`
      by_contra h2
      have h3 : FreeGroup.mk [l] = (FreeGroup.mk [m])⁻¹ := by
        obtain ⟨i, b⟩ := l
        obtain ⟨j, c⟩ := m
        obtain rfl : i = j := h1
        have h4 : b = !c := Bool.eq_not_of_ne h2
        subst h4
        rfl
      obtain ⟨e, he, e'⟩ := hhead m hm
      refine hc.1 e he ?_
      rw [e', ← h3, hl, Sym2.eq_swap]
    · have h1 : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
        rw [FreeGroup.mul_mk]
        rfl
      rw [h1, mul_smul, hy, hl]
    · intro m hm
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hm
      subst hm
      exact ⟨s(x, z), by simp, by rw [← hl, inv_smul_smul]⟩

/-- **Trees** (end of Section 8.5). For a free action, the graph of the free generators and their inverses has no
cycles. So each of its components is a tree. -/
theorem isAcyclic_freeGenerators {X : Type*} [MulAction (FreeGroup Bool) X]
    (hfree : IsFreeAction (FreeGroup Bool) X) : (generatorGraph X freeGenerators).IsAcyclic := by
  intro v c hc
  obtain ⟨w, hw, hred, hv, _⟩ := exists_reduced_word c (List.Pairwise.isChain hc.isTrail.edges_nodup)
  have h1 : FreeGroup.mk w = 1 := hfree _ _ hv
  have h2 : FreeGroup.reduce w = [] := by
    have h3 := congrArg FreeGroup.toWord h1
    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_one] at h3
  rw [hred.reduce_eq] at h2
  subst h2
  exact hc.not_nil (SimpleGraph.Walk.length_eq_zero_iff.1 hw.symm)

/-! ### The space -/

/-- The set `Γ × ℕ`, with a topology that depends on the element `a`. -/
@[ext] structure TailSpace (a : Γ) where
  /-- The element of the group. -/
  pt : Γ
  /-- The level. -/
  level : ℕ

namespace TailSpace

variable {a : Γ}

/-- The basic neighborhood `U(g, M)` of the point `(g, 0)`: this point, and at each level `n ≥ M` the
two points `(g, n)` and `(g a ^ (2 n + 1), n)`. -/
def tail (a g : Γ) (M : ℕ) : Set (TailSpace a) :=
  {p | p = ⟨g, 0⟩ ∨ M ≤ p.level ∧ (p.pt = g ∨ p.pt = g * a ^ (2 * p.level + 1))}

theorem tail_anti (g : Γ) {M N : ℕ} (h : M ≤ N) : tail a g N ⊆ tail a g M :=
  fun _ hp => hp.imp id fun h2 => ⟨h.trans h2.1, h2.2⟩

/-- **The topology.** A set is open if around each of its points `(g, 0)` it contains some `U(g, M)`,
`M ≥ 1`. The points at positive levels are isolated. -/
instance : TopologicalSpace (TailSpace a) where
  IsOpen U := ∀ g : Γ, (⟨g, 0⟩ : TailSpace a) ∈ U → ∃ M, 1 ≤ M ∧ tail a g M ⊆ U
  isOpen_univ := fun _ _ => ⟨1, le_rfl, Set.subset_univ _⟩
  isOpen_inter := fun U V hU hV g hg => by
    obtain ⟨M, hM, h1⟩ := hU g hg.1
    obtain ⟨N, _, h2⟩ := hV g hg.2
    exact ⟨max M N, hM.trans (le_max_left _ _), Set.subset_inter
      ((tail_anti g (le_max_left _ _)).trans h1) ((tail_anti g (le_max_right _ _)).trans h2)⟩
  isOpen_sUnion := fun 𝒰 h𝒰 g ⟨U, hU, hg⟩ => by
    obtain ⟨M, hM, h1⟩ := h𝒰 U hU g hg
    exact ⟨M, hM, h1.trans (Set.subset_sUnion_of_mem hU)⟩

theorem isOpen_iff {U : Set (TailSpace a)} :
    IsOpen U ↔ ∀ g : Γ, (⟨g, 0⟩ : TailSpace a) ∈ U → ∃ M, 1 ≤ M ∧ tail a g M ⊆ U := Iff.rfl

theorem eq_of_mem_tail {g k : Γ} {M : ℕ} (hM : 1 ≤ M) (h : (⟨k, 0⟩ : TailSpace a) ∈ tail a g M) :
    k = g := by
  rcases h with h | ⟨h, _⟩
  · exact congrArg pt h
  · exact absurd h (by simp only [not_le]; omega)

/-- Two tails at different points meet only at finitely many levels. -/
theorem exists_disjoint (ha : Function.Injective fun n : ℕ => a ^ n) {g k : Γ} (hgk : k ≠ g) :
    ∃ M, 1 ≤ M ∧ Disjoint (tail a k M) (tail a g 1) := by
  have h1 : ∀ x : Γ, ∃ N, ∀ n, N ≤ n → a ^ (2 * n + 1) ≠ x := by
    intro x
    by_cases h : ∃ m, a ^ (2 * m + 1) = x
    · obtain ⟨m, hm⟩ := h
      refine ⟨m + 1, fun n hn e => ?_⟩
      have h2 : 2 * n + 1 = 2 * m + 1 := ha (e.trans hm.symm)
      omega
    · exact ⟨0, fun n _ e => h ⟨n, e⟩⟩
  obtain ⟨N₁, hN₁⟩ := h1 (g⁻¹ * k)
  obtain ⟨N₂, hN₂⟩ := h1 (k⁻¹ * g)
  refine ⟨N₁ + N₂ + 1, by omega, Set.disjoint_left.2 fun p hp hp' => ?_⟩
  rcases hp with rfl | ⟨hn, hp⟩
  · exact hgk (eq_of_mem_tail le_rfl hp')
  rcases hp' with rfl | ⟨_, hp'⟩
  · simp at hn
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · exact hgk (hp.symm.trans hp')
  · exact hN₁ p.level (by omega) (eq_inv_mul_iff_mul_eq.2 (hp'.symm.trans hp))
  · exact hN₂ p.level (by omega) (eq_inv_mul_iff_mul_eq.2 (hp.symm.trans hp'))
  · exact hgk (mul_right_cancel (hp.symm.trans hp'))

theorem isClopen_tail (ha : Function.Injective fun n : ℕ => a ^ n) (g : Γ) {M : ℕ} (hM : 1 ≤ M) :
    IsClopen (tail a g M) := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff]
    intro k hk
    have hkg : k ≠ g := by
      rintro rfl
      exact hk (Or.inl rfl)
    obtain ⟨N, hN, h1⟩ := exists_disjoint ha hkg
    exact ⟨N, hN, fun p hp hp' => Set.disjoint_left.1 h1 hp (tail_anti g hM hp')⟩
  · rw [isOpen_iff]
    intro k hk
    obtain rfl := eq_of_mem_tail hM hk
    exact ⟨M, hM, subset_rfl⟩

theorem isClosed_singleton' (q : TailSpace a) : IsClosed ({q} : Set (TailSpace a)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro k hk
  refine ⟨q.level + 1, by omega, fun p hp hpq => ?_⟩
  obtain rfl : p = q := hpq
  rcases hp with hp | ⟨hp, _⟩
  · exact hk hp.symm
  · omega

/-- The space has a base of clopen sets. -/
theorem exists_clopen (ha : Function.Injective fun n : ℕ => a ^ n) (p : TailSpace a)
    {U : Set (TailSpace a)} (hU : IsOpen U) (hp : p ∈ U) : ∃ C, IsClopen C ∧ p ∈ C ∧ C ⊆ U := by
  obtain ⟨g, _ | n⟩ := p
  · obtain ⟨M, hM, h1⟩ := isOpen_iff.1 hU g hp
    exact ⟨tail a g M, isClopen_tail ha g hM, Or.inl rfl, h1⟩
  · refine ⟨{⟨g, n + 1⟩}, ⟨isClosed_singleton' _, isOpen_iff.2 fun k hk => ?_⟩, rfl,
      Set.singleton_subset_iff.2 hp⟩
    exact absurd (congrArg level hk) (by simp)

theorem t2Space (ha : Function.Injective fun n : ℕ => a ^ n) : T2Space (TailSpace a) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨C, hC, hpC, h1⟩ := exists_clopen ha p (isClosed_singleton' q).isOpen_compl hpq
  exact ⟨C, Cᶜ, hC.2, hC.compl.2, hpC, fun h => h1 h rfl, disjoint_compl_right⟩

theorem regularSpace (ha : Function.Injective fun n : ℕ => a ^ n) :
    RegularSpace (TailSpace a) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun p s hs => ?_
  obtain ⟨U, hUs, hU, hp⟩ := mem_nhds_iff.1 hs
  obtain ⟨C, hC, hpC, h1⟩ := exists_clopen ha p hU hp
  exact ⟨C, hC.2.mem_nhds hpC, hC.1, h1.trans hUs⟩

instance [Countable Γ] : Countable (TailSpace a) :=
  Function.Injective.countable (f := fun p : TailSpace a => (p.pt, p.level)) fun _ _ h =>
    TailSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Left multiplication in the first coordinate. -/
instance : MulAction Γ (TailSpace a) where
  smul s p := ⟨s * p.pt, p.level⟩
  one_smul _ := TailSpace.ext (one_mul _) rfl
  mul_smul _ _ _ := TailSpace.ext (mul_assoc _ _ _) rfl

theorem smul_def (s : Γ) (p : TailSpace a) : s • p = ⟨s * p.pt, p.level⟩ := rfl

/-- Each group element is a homeomorphism, because it sends `U(g, M)` into `U(s g, M)`. -/
instance : ContinuousConstSMul Γ (TailSpace a) := by
  refine ⟨fun s => continuous_def.2 fun U hU => isOpen_iff.2 fun g hg => ?_⟩
  obtain ⟨M, hM, h1⟩ := isOpen_iff.1 hU (s * g) hg
  refine ⟨M, hM, fun p hp => h1 ?_⟩
  rcases hp with rfl | ⟨h2, h3⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨h2, h3.imp (fun e => ?_) fun e => ?_⟩
    · exact congrArg (fun y => s * y) e
    · exact (congrArg (fun y => s * y) e).trans (mul_assoc _ _ _).symm

theorem isFreeAction : IsFreeAction Γ (TailSpace a) := fun _ _ h =>
  mul_right_cancel ((congrArg pt h).trans (one_mul _).symm)

/-- **No clopen set contains exactly one end of every edge `{x, a • x}`.** It would contain both or
neither of the points `(1, n)` and `(a ^ (2 n + 1), n)` for all large `n`, and these are joined by a
path of `2 n + 1` edges. -/
theorem no_clopen_side {A : Set (TailSpace a)} (hA : IsClopen A) (h : ∀ x, x ∈ A ↔ a • x ∉ A) :
    False := by
  have heven : ∀ (n : ℕ) (x : TailSpace a), a ^ (2 * n) • x ∈ A ↔ x ∈ A := by
    intro n x
    induction n with
    | zero => rw [Nat.mul_zero, pow_zero, one_smul]
    | succ n ih =>
      have e : a ^ (2 * (n + 1)) • x = a • a • a ^ (2 * n) • x := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, pow_succ', pow_succ', mul_smul, mul_smul]
      rw [e, ← ih]
      have h1 := h (a ^ (2 * n) • x)
      have h2 := h (a • a ^ (2 * n) • x)
      tauto
  have hodd : ∀ (n : ℕ) (x : TailSpace a), a ^ (2 * n + 1) • x ∈ A ↔ x ∉ A := by
    intro n x
    have h1 := h (a ^ (2 * n) • x)
    rw [heven, smul_smul, ← pow_succ'] at h1
    tauto
  have hmem : ∀ M, (⟨1, M⟩ : TailSpace a) ∈ tail a 1 M ∧
      a ^ (2 * M + 1) • (⟨1, M⟩ : TailSpace a) ∈ tail a 1 M := by
    intro M
    refine ⟨Or.inr ⟨le_rfl, Or.inl rfl⟩, Or.inr ⟨le_rfl, Or.inr ?_⟩⟩
    change a ^ (2 * M + 1) * 1 = 1 * a ^ (2 * M + 1)
    rw [mul_one, one_mul]
  by_cases h0 : (⟨1, 0⟩ : TailSpace a) ∈ A
  · obtain ⟨M, _, h1⟩ := isOpen_iff.1 hA.2 1 h0
    exact (hodd M _).1 (h1 (hmem M).2) (h1 (hmem M).1)
  · obtain ⟨M, _, h1⟩ := isOpen_iff.1 hA.compl.2 1 h0
    exact h1 (hmem M).2 ((hodd M _).2 (h1 (hmem M).1))

end TailSpace

/-- **The example at the end of Section 8.5**, for a countable group and an element `a` of infinite
order. The paper takes a free generator of the free group on two generators. The action on
`TailSpace a` is as in Corollary 8.5, and no clopen set contains exactly one end of every edge
`{x, a • x}`. -/
theorem example85 [Countable Γ] {a : Γ} (ha : Function.Injective fun n : ℕ => a ^ n) :
    T2Space (TailSpace a) ∧ RegularSpace (TailSpace a) ∧ Countable (TailSpace a) ∧
      ContinuousConstSMul Γ (TailSpace a) ∧ IsFreeAction Γ (TailSpace a) ∧
      ¬∃ A : Set (TailSpace a), IsClopen A ∧ ∀ x, x ∈ A ↔ a • x ∉ A :=
  ⟨TailSpace.t2Space ha, TailSpace.regularSpace ha, inferInstance, inferInstance,
    TailSpace.isFreeAction, fun ⟨_, hA, h⟩ => TailSpace.no_clopen_side hA h⟩

end Paper1
