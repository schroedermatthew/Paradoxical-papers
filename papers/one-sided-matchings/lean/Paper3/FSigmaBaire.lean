import Paper3.Basic

/-!
# Paper 3, §8.3: `F_σ` fibers imply Baire class 1 on compact zero-dimensional spaces

Defines `IsFSigma` (countable unions of closed sets) and proves `baireOne_of_fSigma_fibers`:
on a compact zero-dimensional metrizable space, any map to a finite discrete type whose fibers
are `F_σ` is a pointwise limit of locally constant maps.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### §8.3: `F_σ` fibers imply Baire class 1 on compact zero-dimensional spaces -/

/-- A subset of a topological space is `F_σ` if it is a countable union of closed sets. -/
def IsFSigma {V : Type*} [TopologicalSpace V] (S : Set V) : Prop :=
  ∃ F : ℕ → Set V, (∀ n, IsClosed (F n)) ∧ S = ⋃ n, F n

theorem IsFSigma.of_isClosed {V : Type*} [TopologicalSpace V] {S : Set V} (h : IsClosed S) :
    IsFSigma S := ⟨fun _ => S, fun _ => h, (Set.iUnion_const S).symm⟩

theorem IsFSigma.of_isOpen {V : Type*} [TopologicalSpace V] [SecondCountableTopology V]
    (hbasis : TopologicalSpace.IsTopologicalBasis {U : Set V | IsClopen U})
    {S : Set V} (h : IsOpen S) : IsFSigma S := by
  -- Every open set in a second-countable space with a clopen base is a countable union of clopens.
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis V
  let A : Set (Set V) := {U ∈ B | ∃ C : Set V, IsClopen C ∧ U ⊆ C ∧ C ⊆ S}
  have hAcount : A.Countable := hBcount.mono fun _ h => h.1
  let pick (U : Set V) : Set V :=
    if hU : ∃ C : Set V, IsClopen C ∧ U ⊆ C ∧ C ⊆ S then Classical.choose hU else ∅
  have hpick_cl : ∀ U, IsClosed (pick U) := fun U => by
    simp only [pick]
    split_ifs with hU
    · exact (Classical.choose_spec hU).1.isClosed
    · exact isClosed_empty
  have hS : S = ⋃ U ∈ A, pick U := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨C, hCcl, hxC, hCS⟩ := hbasis.isOpen_iff.mp h x hx
      obtain ⟨U, hUB, hxU, hUC⟩ := hBbasis.isOpen_iff.mp hCcl.isOpen x hxC
      have hex : ∃ C' : Set V, IsClopen C' ∧ U ⊆ C' ∧ C' ⊆ S := ⟨C, hCcl, hUC, hCS⟩
      refine ⟨U, ⟨hUB, hex⟩, ?_⟩
      simp only [pick, dite_eq_left hex]
      exact (Classical.choose_spec hex).2.1 hxU
    · rintro ⟨U, ⟨_, hex⟩, hx⟩
      simp only [pick, dite_eq_left hex] at hx
      exact (Classical.choose_spec hex).2.2 hx
  by_cases hemp : A.Nonempty
  · obtain ⟨e, he⟩ := hAcount.exists_eq_range hemp
    refine ⟨fun n => pick (e n), fun n => hpick_cl (e n), ?_⟩
    rw [hS, he, Set.biUnion_range]
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.biUnion_empty] at hS
    rw [hS]
    exact .of_isClosed isClosed_empty

theorem IsFSigma.union {V : Type*} [TopologicalSpace V] {A B : Set V}
    (hA : IsFSigma A) (hB : IsFSigma B) : IsFSigma (A ∪ B) := by
  obtain ⟨F, hF, rfl⟩ := hA
  obtain ⟨G, hG, rfl⟩ := hB
  refine ⟨fun n => F n ∪ G n, fun n => (hF n).union (hG n), ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨n, h⟩ | ⟨n, h⟩)
    · exact ⟨n, Or.inl h⟩
    · exact ⟨n, Or.inr h⟩
  · rintro ⟨n, h | h⟩
    · exact Or.inl ⟨n, h⟩
    · exact Or.inr ⟨n, h⟩

theorem IsFSigma.inter {V : Type*} [TopologicalSpace V] {A B : Set V}
    (hA : IsFSigma A) (hB : IsFSigma B) : IsFSigma (A ∩ B) := by
  obtain ⟨F, hF, rfl⟩ := hA
  obtain ⟨G, hG, rfl⟩ := hB
  let e := Nat.pairEquiv
  refine ⟨fun k => F (e.symm k).1 ∩ G (e.symm k).2,
    fun k => (hF _).inter (hG _), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨e (m, n), by simpa using hm, by simpa using hn⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨⟨(e.symm k).1, h1⟩, ⟨(e.symm k).2, h2⟩⟩

theorem IsFSigma.iUnion {V ι : Type*} [TopologicalSpace V] [Countable ι]
    {S : ι → Set V} (h : ∀ i, IsFSigma (S i)) : IsFSigma (⋃ i, S i) := by
  by_cases hne : Nonempty ι
  · choose F hF hEq using h
    obtain ⟨g, hg⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n => F (g n).1 (g n).2, fun n => hF _ _, ?_⟩
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      rw [hEq i] at hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n, hn⟩ := hg (i, m)
      exact ⟨n, by rwa [hn]⟩
    · rintro ⟨n, hx⟩
      exact ⟨(g n).1, by rw [hEq]; exact Set.mem_iUnion.mpr ⟨(g n).2, hx⟩⟩
  · have : (⋃ i, S i) = ∅ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i; exact (hne ⟨i⟩).elim
    rw [this]; exact .of_isClosed isClosed_empty

/-- Separating two disjoint closed sets by a clopen set in a compact space with a clopen base. -/
theorem exists_isClopen_separating {V : Type*} [TopologicalSpace V] [CompactSpace V]
    (hbasis : TopologicalSpace.IsTopologicalBasis {U : Set V | IsClopen U})
    {A B : Set V} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ W : Set V, IsClopen W ∧ A ⊆ W ∧ Disjoint W B := by
  have hcover : ∀ x ∈ A, ∃ U : Set V, IsClopen U ∧ x ∈ U ∧ Disjoint U B := by
    intro x hx
    have hxB : x ∈ Bᶜ := Set.disjoint_left.mp hd hx
    obtain ⟨U, hUcl, hxU, hUB⟩ := hbasis.isOpen_iff.mp hB.isOpen_compl x hxB
    exact ⟨U, hUcl, hxU, Set.disjoint_right.mpr fun y hyB hyU => hUB hyU hyB⟩
  choose U hUcl hxU hUB using fun x : A => hcover x.1 x.2
  have hcomp : IsCompact A := hA.isCompact
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x : A => U x) (fun x => (hUcl x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine ⟨⋃ x ∈ s, U x, ?_, hs, ?_⟩
  · have : (⋃ x ∈ s, U x) = ⋃ x : {a // a ∈ s}, U x.1 := by ext y; simp
    rw [this]
    exact ⟨isClosed_iUnion_of_finite fun x => (hUcl x.1).isClosed,
           isOpen_iUnion fun x => (hUcl x.1).isOpen⟩
  · rw [Set.disjoint_iUnion₂_left]
    intro x _
    exact hUB x

/-- **§8.3 (last paragraph)**: on a compact space with a clopen base, any function to a finite
type whose fibers are `F_σ` is Baire class 1 (pointwise limit of locally constant maps). -/
theorem baireOne_of_fSigma_fibers {V α : Type*} [TopologicalSpace V] [CompactSpace V]
    [Fintype α] [Nonempty α]
    (hbasis : TopologicalSpace.IsTopologicalBasis {U : Set V | IsClopen U})
    {f : V → α} (hf : ∀ a : α, IsFSigma (f ⁻¹' {a})) : BaireOne f := by
  choose F hF hEq using hf
  -- Monotone exhaustion `K a n = ⋃ m ≤ n, F a m`.
  let K (a : α) (n : ℕ) : Set V := ⋃ m ∈ Finset.range (n + 1), F a m
  have hK_closed : ∀ a n, IsClosed (K a n) := fun a n => by
    have : K a n = ⋃ m : {m // m ∈ Finset.range (n + 1)}, F a m.1 := by ext x; simp [K]
    rw [this]
    exact isClosed_iUnion_of_finite fun m => hF a m.1
  have hK_sub : ∀ a n, K a n ⊆ f ⁻¹' {a} := fun a n x hx => by
    rw [hEq a]
    simp only [K, Set.mem_iUnion] at hx ⊢
    obtain ⟨m, _, hm⟩ := hx
    exact ⟨m, hm⟩
  -- For each `n` and `a`, separate `K a n` from `⋃ b ≠ a, K b n` by a clopen `W a n`.
  have hsep : ∀ n (a : α), ∃ W : Set V, IsClopen W ∧ K a n ⊆ W ∧
      Disjoint W (⋃ b ∈ Finset.univ.erase a, K b n) := by
    intro n a
    have hB : IsClosed (⋃ b ∈ Finset.univ.erase a, K b n) := by
      have : (⋃ b ∈ Finset.univ.erase a, K b n) = ⋃ b : {b // b ∈ Finset.univ.erase a}, K b.1 n := by
        ext x; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun b => hK_closed b.1 n
    have hd : Disjoint (K a n) (⋃ b ∈ Finset.univ.erase a, K b n) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      rw [Set.disjoint_left]
      intro x hxa hxb
      have ha : f x = a := hK_sub a n hxa
      have hb' : f x = b := hK_sub b n hxb
      exact (Finset.mem_erase.mp hb).1 (hb'.symm.trans ha)
    exact exists_isClopen_separating hbasis (hK_closed a n) hB hd
  choose W hWcl hKW hWdisj using hsep
  -- Make the `W a n` pairwise disjoint by taking successive differences along `Fintype.equivFin α`.
  let e := (Fintype.equivFin α).symm
  let U (n : ℕ) (j : Fin (Fintype.card α)) : Set V :=
    W n (e j) \ ⋃ (i : Fin (Fintype.card α)) (_ : i < j), W n (e i)
  have hUcl : ∀ n j, IsClopen (U n j) := fun n j => by
    refine (hWcl n (e j)).diff ?_
    have : (⋃ (i : Fin (Fintype.card α)) (_ : i < j), W n (e i)) =
        ⋃ i : {i : Fin (Fintype.card α) // i < j}, W n (e i.1) := by ext x; simp
    rw [this]
    exact ⟨isClosed_iUnion_of_finite fun i => (hWcl n (e i.1)).isClosed,
           isOpen_iUnion fun i => (hWcl n (e i.1)).isOpen⟩
  have hKU : ∀ n j, K (e j) n ⊆ U n j := fun n j x hx => by
    refine ⟨hKW n (e j) hx, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi hxi
    have hne : e j ≠ e i := fun h => ne_of_lt hi (e.injective h).symm
    have hmem : x ∈ ⋃ b ∈ Finset.univ.erase (e i), K b n :=
      Set.mem_iUnion₂.mpr ⟨e j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hx⟩
    exact Set.disjoint_left.mp (hWdisj n (e i)) hxi hmem
  have hUdisj : ∀ n i j, i ≠ j → Disjoint (U n i) (U n j) := fun n i j hij => by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj =>
        hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact Set.disjoint_right.mpr fun x hxj hxi =>
        hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  -- Build locally constant `approx n : V → α` using `e j` on `U n j` and default elsewhere.
  let d0 : α := Classical.arbitrary α
  let approx (n : ℕ) (x : V) : α :=
    if h : ∃ j, x ∈ U n j then e (Classical.choose h) else d0
  have happrox_lc : ∀ n, IsLocallyConstant (approx n) := fun n => by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases h : ∃ j, x ∈ U n j
    · set j := Classical.choose h
      have hj : x ∈ U n j := Classical.choose_spec h
      filter_upwards [(hUcl n j).isOpen.mem_nhds hj] with y hy
      have hyex : ∃ i, y ∈ U n i := ⟨j, hy⟩
      have huniq : Classical.choose hyex = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hUdisj n _ j hne) (Classical.choose_spec hyex) hy
      simp [approx, h, hyex, huniq, j]
    · have hcl : IsClopen (⋃ j, U n j) :=
        ⟨isClosed_iUnion_of_finite fun j => (hUcl n j).isClosed,
         isOpen_iUnion fun j => (hUcl n j).isOpen⟩
      have hxcomp : x ∈ (⋃ j, U n j)ᶜ := by simpa [Set.mem_iUnion] using h
      filter_upwards [hcl.isClosed.isOpen_compl.mem_nhds hxcomp] with y hy
      have hynot : ¬ ∃ j, y ∈ U n j := by simpa [Set.mem_iUnion] using hy
      simp [approx, h, hynot]
  refine ⟨approx, happrox_lc, fun x => ?_⟩
  have hfx : x ∈ f ⁻¹' {f x} := rfl
  rw [hEq (f x)] at hfx
  obtain ⟨m0, hm0⟩ := Set.mem_iUnion.mp hfx
  rw [eventually_atTop]
  refine ⟨m0, fun n hn => ?_⟩
  let j0 := e.symm (f x)
  have hxK : x ∈ K (e j0) n := by
    simp only [K, j0, e.apply_symm_apply, Set.mem_iUnion]
    exact ⟨m0, Finset.mem_range.mpr (by omega), hm0⟩
  have hxU : x ∈ U n j0 := hKU n j0 hxK
  have hex : ∃ j, x ∈ U n j := ⟨j0, hxU⟩
  have hch : Classical.choose hex = j0 := by
    by_contra hne
    exact Set.disjoint_left.mp (hUdisj n _ j0 hne) (Classical.choose_spec hex) hxU
  simp [approx, hex, hch, j0]

end Paper3
