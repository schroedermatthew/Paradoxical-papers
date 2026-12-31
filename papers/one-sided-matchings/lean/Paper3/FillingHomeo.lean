import Paper3.ClopenPartitions

/-!
# Paper 3, Appendix B.1 (Rules 1–2): Clopen splitting and charge-preserving homeomorphisms

Proves Rule 1 (`Filling.split_fin`) and Rule 2 (`Filling.exists_presHomeo`) by back-and-forth
refinement of paired finite clopen partitions (`PairedPart`, `refineA`, `swap`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-! ### 2. Three consequences of Filling (Appendix B.1, Rules 1–3) -/

/-- **Rule 1**: A nonempty clopen set can be split into `r ≥ 1` pairwise disjoint nonempty clopen
cells of any prescribed list of charges summing to its charge. -/
theorem Filling.split_fin {X Γ : Type*} [TopologicalSpace X] [AddCommGroup Γ]
    {μ : ClopenCharge X Γ} (hF : μ.Filling) {U : {S : Set X // IsClopen S}} (hUne : U.1.Nonempty)
    {r : ℕ} (hr : 0 < r) (w : Fin r → Γ) (hsum : ∑ i, w i = μ.val U) :
    ∃ V : Fin r → {S : Set X // IsClopen S},
      (∀ i, (V i).1.Nonempty) ∧
      (Pairwise fun i j => Disjoint (V i).1 (V j).1) ∧
      (⋃ i, (V i).1) = U.1 ∧
      (∀ i, μ.val (V i) = w i) := by
  induction r generalizing U with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => U, fun _ => hUne, fun i j hij => (hij (Fin.ext (by omega))).elim,
        by ext x; simp, fun i => ?_⟩
      have h0 : i = 0 := Fin.ext (by omega)
      subst h0
      simpa using hsum.symm
    | succ m =>
      obtain ⟨V₀, hV₀ne, hV₀U, hV₀w⟩ := hF U hUne (w 0)
      let R : {S : Set X // IsClopen S} := ⟨U.1 \ V₀.1, U.2.diff V₀.2⟩
      have hRne : R.1.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hV₀U.2 hemp
      have hRcharge : ∑ i : Fin (m + 1), w i.succ = μ.val R := by
        have hsd := μ.sdiff_eq hV₀U.1
        change μ.val R = μ.val U - μ.val V₀ at hsd
        rw [hsd, hV₀w, ← hsum, Fin.sum_univ_succ (f := w)]
        abel
      obtain ⟨V', hV'ne, hV'disj, hV'un, hV'w⟩ :=
        ih hRne (Nat.zero_lt_succ m) (fun i => w i.succ) hRcharge
      refine ⟨Fin.cons V₀ V', ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hV₀ne hV'ne i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j' =>
            have hsub : (V' j').1 ⊆ R.1 := hV'un ▸ Set.subset_iUnion (fun k => (V' k).1) j'
            exact Set.disjoint_left.mpr fun x hx0 hx' => (hsub hx').2 hx0
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            have hsub : (V' i').1 ⊆ R.1 := hV'un ▸ Set.subset_iUnion (fun k => (V' k).1) i'
            exact Set.disjoint_left.mpr fun x hx' hx0 => (hsub hx').2 hx0
          | succ j' =>
            exact hV'disj (fun h => hij (congrArg Fin.succ h))
      · ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.cases (fun h => hV₀U.1 h) (fun i' h => ?_) i hi
          exact (hV'un ▸ Set.mem_iUnion.mpr ⟨i', h⟩).1
        · intro hxU
          by_cases hx0 : x ∈ V₀.1
          · exact ⟨0, hx0⟩
          · have hxR : x ∈ R.1 := ⟨hxU, hx0⟩
            rw [← hV'un, Set.mem_iUnion] at hxR
            obtain ⟨i', hi'⟩ := hxR
            exact ⟨i'.succ, hi'⟩
      · intro i; refine Fin.cases hV₀w hV'w i

/-- A finite paired clopen partition of two spaces `A, B` with matching cell charges. -/
structure PairedPart (A B : Type*) [TopologicalSpace A] [TopologicalSpace B]
    {Γ : Type*} [AddCommGroup Γ] (μ : ClopenCharge A Γ) (ν : ClopenCharge B Γ) where
  n : ℕ
  cellA : Fin n → {S : Set A // IsClopen S}
  cellB : Fin n → {S : Set B // IsClopen S}
  neA : ∀ i, (cellA i).1.Nonempty
  neB : ∀ i, (cellB i).1.Nonempty
  disjA : Pairwise fun i j => Disjoint (cellA i).1 (cellA j).1
  disjB : Pairwise fun i j => Disjoint (cellB i).1 (cellB j).1
  covA : (⋃ i, (cellA i).1) = Set.univ
  covB : (⋃ i, (cellB i).1) = Set.univ
  charge_eq : ∀ i, μ.val (cellA i) = ν.val (cellB i)

/-- Refine a `PairedPart` on the `A` side to mesh `< ε` using Rule 1 on the `B` side. -/
theorem PairedPart.refineA {A B Γ : Type*} [MetricSpace A] [CompactSpace A]
    [TopologicalSpace B] [AddCommGroup Γ]
    (hBasisA : TopologicalSpace.IsTopologicalBasis {U : Set A | IsClopen U})
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ} (hν : ν.Filling)
    (P : PairedPart A B μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P' : PairedPart A B μ ν) (proj : Fin P'.n → Fin P.n),
      (∀ k, (P'.cellA k).1 ⊆ (P.cellA (proj k)).1) ∧
      (∀ k, (P'.cellB k).1 ⊆ (P.cellB (proj k)).1) ∧
      (∀ k, ∀ x ∈ (P'.cellA k).1, ∀ y ∈ (P'.cellA k).1, dist x y < ε) := by
  -- For each `i : Fin P.n`, partition `P.cellA i` to mesh `< ε`, then split `P.cellB i` by Rule 1!
  have hstep : ∀ i : Fin P.n,
      ∃ (m : ℕ) (VA : Fin m → {S : Set A // IsClopen S}) (VB : Fin m → {S : Set B // IsClopen S}),
        (∀ j, (VA j).1.Nonempty) ∧ (∀ j, (VB j).1.Nonempty) ∧
        (Pairwise fun j₁ j₂ => Disjoint (VA j₁).1 (VA j₂).1) ∧
        (Pairwise fun j₁ j₂ => Disjoint (VB j₁).1 (VB j₂).1) ∧
        (⋃ j, (VA j).1) = (P.cellA i).1 ∧ (⋃ j, (VB j).1) = (P.cellB i).1 ∧
        (∀ j, μ.val (VA j) = ν.val (VB j)) ∧
        (∀ j, ∀ x ∈ (VA j).1, ∀ y ∈ (VA j).1, dist x y < ε) := fun i => by
    obtain ⟨m, VA, hneA, hdisjA, hunA, hdiamA⟩ :=
      exists_clopen_partition_diam_lt hBasisA (P.cellA i).2 hε
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨x, hx⟩ := P.neA i
      rw [← hunA] at hx; simp at hx
    have hsum : ∑ j : Fin m, μ.val (VA j) = ν.val (P.cellB i) := by
      rw [← P.charge_eq i]
      have hbi : (⋃ j ∈ (Finset.univ : Finset (Fin m)), (VA j).1) = (P.cellA i).1 := by
        simpa using hunA
      have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set _) (fun j => (VA j).1) :=
        fun j₁ _ j₂ _ hne => hdisjA hne
      have h := μ.sum_biUnion Finset.univ VA hpw
      rw [μ.val_eq_of_eq _ (P.cellA i).2 hbi] at h
      exact h.symm
    obtain ⟨VB, hneB, hdisjB, hunB, hchB⟩ :=
      Filling.split_fin hν (P.neB i) hmpos (fun j => μ.val (VA j)) hsum
    exact ⟨m, VA, VB, hneA, hneB, hdisjA, hdisjB, hunA, hunB, fun j => (hchB j).symm, hdiamA⟩
  let m (i : Fin P.n) : ℕ := Classical.choose (hstep i)
  let VA (i : Fin P.n) : Fin (m i) → {S : Set A // IsClopen S} := Classical.choose (Classical.choose_spec (hstep i))
  let VB (i : Fin P.n) : Fin (m i) → {S : Set B // IsClopen S} :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep i)))
  have hspec (i : Fin P.n) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep i)))
  -- Flatten the sigma type `(i : Fin P.n) × Fin (m i)` to `Fin N` via `Fintype.equivFin`!
  let Idx := Σ i : Fin P.n, Fin (m i)
  let N := Fintype.card Idx
  let e : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  let P' : PairedPart A B μ ν :=
    { n := N
      cellA := fun k => VA (e k).1 (e k).2
      cellB := fun k => VB (e k).1 (e k).2
      neA := fun k => (hspec (e k).1).1 (e k).2
      neB := fun k => (hspec (e k).1).2.1 (e k).2
      disjA := fun k₁ k₂ hne => by
        have he : e k₁ ≠ e k₂ := fun h => hne (e.injective h)
        by_cases h1 : (e k₁).1 = (e k₂).1
        · rcases e1 : e k₁ with ⟨i₁, j₁⟩
          rcases e2 : e k₂ with ⟨i₂, j₂⟩
          rw [e1, e2] at h1 he; dsimp at h1; subst h1
          have hj : j₁ ≠ j₂ := fun h => he (by rw [h])
          dsimp only; rw [e1, e2]
          exact (hspec i₁).2.2.1 hj
        · have hsub1 : (VA (e k₁).1 (e k₁).2).1 ⊆ (P.cellA (e k₁).1).1 :=
            (hspec (e k₁).1).2.2.2.2.1 ▸ Set.subset_iUnion (fun j => (VA (e k₁).1 j).1) (e k₁).2
          have hsub2 : (VA (e k₂).1 (e k₂).2).1 ⊆ (P.cellA (e k₂).1).1 :=
            (hspec (e k₂).1).2.2.2.2.1 ▸ Set.subset_iUnion (fun j => (VA (e k₂).1 j).1) (e k₂).2
          exact (P.disjA h1).mono hsub1 hsub2
      disjB := fun k₁ k₂ hne => by
        have he : e k₁ ≠ e k₂ := fun h => hne (e.injective h)
        by_cases h1 : (e k₁).1 = (e k₂).1
        · rcases e1 : e k₁ with ⟨i₁, j₁⟩
          rcases e2 : e k₂ with ⟨i₂, j₂⟩
          rw [e1, e2] at h1 he; dsimp at h1; subst h1
          have hj : j₁ ≠ j₂ := fun h => he (by rw [h])
          dsimp only; rw [e1, e2]
          exact (hspec i₁).2.2.2.1 hj
        · have hsub1 : (VB (e k₁).1 (e k₁).2).1 ⊆ (P.cellB (e k₁).1).1 :=
            (hspec (e k₁).1).2.2.2.2.2.1 ▸ Set.subset_iUnion (fun j => (VB (e k₁).1 j).1) (e k₁).2
          have hsub2 : (VB (e k₂).1 (e k₂).2).1 ⊆ (P.cellB (e k₂).1).1 :=
            (hspec (e k₂).1).2.2.2.2.2.1 ▸ Set.subset_iUnion (fun j => (VB (e k₂).1 j).1) (e k₂).2
          exact (P.disjB h1).mono hsub1 hsub2
      covA := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ i, (P.cellA i).1 := by rw [P.covA]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rw [← (hspec i).2.2.2.2.1, Set.mem_iUnion] at hi
        obtain ⟨j, hj⟩ := hi
        refine ⟨e.symm ⟨i, j⟩, ?_⟩
        rw [e.apply_symm_apply]; exact hj
      covB := by
        ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hy : y ∈ ⋃ i, (P.cellB i).1 := by rw [P.covB]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        rw [← (hspec i).2.2.2.2.2.1, Set.mem_iUnion] at hi
        obtain ⟨j, hj⟩ := hi
        refine ⟨e.symm ⟨i, j⟩, ?_⟩
        rw [e.apply_symm_apply]; exact hj
      charge_eq := fun k => (hspec (e k).1).2.2.2.2.2.2.1 (e k).2 }
  refine ⟨P', fun k => (e k).1, ?_, ?_, ?_⟩
  · intro k
    exact (hspec (e k).1).2.2.2.2.1 ▸ Set.subset_iUnion (fun j => (VA (e k).1 j).1) (e k).2
  · intro k
    exact (hspec (e k).1).2.2.2.2.2.1 ▸ Set.subset_iUnion (fun j => (VB (e k).1 j).1) (e k).2
  · intro k; exact (hspec (e k).1).2.2.2.2.2.2.2 (e k).2

/-- Swap `A` and `B` in a `PairedPart`. -/
def PairedPart.swap {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddCommGroup Γ]
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ} (P : PairedPart A B μ ν) :
    PairedPart B A ν μ where
  n := P.n
  cellA := P.cellB
  cellB := P.cellA
  neA := P.neB
  neB := P.neA
  disjA := P.disjB
  disjB := P.disjA
  covA := P.covB
  covB := P.covA
  charge_eq := fun i => (P.charge_eq i).symm

/-- **Rule 2**: Two Cantor spaces with filling charges of equal total admit a charge-preserving
homeomorphism (back-and-forth construction). -/
theorem Filling.exists_presHomeo {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [AddCommGroup Γ] (hCA : IsCantor A) (hCB : IsCantor B)
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ}
    (hμ : μ.Filling) (hν : ν.Filling) (htot : μ.total = ν.total) :
    ∃ f : A ≃ₜ B, μ.Preserves ν f := by
  have := hCA.metrizable
  have := hCB.metrizable
  have := hCA.compact
  have := hCB.compact
  let : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
  let : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
  -- Build nested sequence `P k : PairedPart A B μ ν` with both meshes `< 1 / (k + 1)` for `k ≥ 1`!
  let P0 : PairedPart A B μ ν :=
    { n := 1
      cellA := fun _ => ⟨Set.univ, isClopen_univ⟩
      cellB := fun _ => ⟨Set.univ, isClopen_univ⟩
      neA := fun _ => by obtain ⟨a⟩ := hCA.nonempty; exact ⟨a, trivial⟩
      neB := fun _ => by obtain ⟨b⟩ := hCB.nonempty; exact ⟨b, trivial⟩
      disjA := fun i j hij => (hij (Subsingleton.elim i j)).elim
      disjB := fun i j hij => (hij (Subsingleton.elim i j)).elim
      covA := by ext x; simp
      covB := by ext y; simp
      charge_eq := fun _ => htot }
  -- Recursive refinement step: refine A then B to mesh `< 1 / (k + 1)`!
  have hstep : ∀ (k : ℕ) (P : PairedPart A B μ ν),
      ∃ (P' : PairedPart A B μ ν) (proj : Fin P'.n → Fin P.n),
        (∀ j, (P'.cellA j).1 ⊆ (P.cellA (proj j)).1) ∧
        (∀ j, (P'.cellB j).1 ⊆ (P.cellB (proj j)).1) ∧
        (∀ j, ∀ x ∈ (P'.cellA j).1, ∀ y ∈ (P'.cellA j).1, dist x y < 1 / (k + 1 : ℝ)) ∧
        (∀ j, ∀ x ∈ (P'.cellB j).1, ∀ y ∈ (P'.cellB j).1, dist x y < 1 / (k + 1 : ℝ)) := fun k P => by
    have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    obtain ⟨P1, p1, hA1, hB1, hdA1⟩ := P.refineA hCA.clopenBasis hν hε
    obtain ⟨P2s, p2, hB2, hA2, hdB2⟩ := P1.swap.refineA hCB.clopenBasis hμ hε
    refine ⟨P2s.swap, fun j => p1 (p2 j),
      fun j => (hA2 j).trans (hA1 (p2 j)),
      fun j => (hB2 j).trans (hB1 (p2 j)),
      fun j x hx y hy => hdA1 (p2 j) x (hA2 j hx) y (hA2 j hy),
      hdB2⟩
  let seq : ℕ → PairedPart A B μ ν := Nat.rec P0 (fun k P => Classical.choose (hstep k P))
  let proj (k : ℕ) : Fin (seq (k + 1)).n → Fin (seq k).n :=
    Classical.choose (Classical.choose_spec (hstep k (seq k)))
  have hseq (k : ℕ) := Classical.choose_spec (Classical.choose_spec (hstep k (seq k)))
  -- Unique cell index containing `x : A` (resp. `y : B`) at stage `k`:
  have hidxA : ∀ (k : ℕ) (x : A), ∃ i : Fin (seq k).n, x ∈ ((seq k).cellA i).1 := fun k x => by
    have hx : x ∈ ⋃ i, ((seq k).cellA i).1 := by rw [(seq k).covA]; trivial
    exact Set.mem_iUnion.mp hx
  have hidxB : ∀ (k : ℕ) (y : B), ∃ i : Fin (seq k).n, y ∈ ((seq k).cellB i).1 := fun k y => by
    have hy : y ∈ ⋃ i, ((seq k).cellB i).1 := by rw [(seq k).covB]; trivial
    exact Set.mem_iUnion.mp hy
  let idxA (k : ℕ) (x : A) : Fin (seq k).n := Classical.choose (hidxA k x)
  let idxB (k : ℕ) (y : B) : Fin (seq k).n := Classical.choose (hidxB k y)
  have hmemA (k : ℕ) (x : A) : x ∈ ((seq k).cellA (idxA k x)).1 := Classical.choose_spec (hidxA k x)
  have hmemB (k : ℕ) (y : B) : y ∈ ((seq k).cellB (idxB k y)).1 := Classical.choose_spec (hidxB k y)
  have huniqA : ∀ (k : ℕ) (x : A) (i : Fin (seq k).n), x ∈ ((seq k).cellA i).1 → i = idxA k x := fun k x i hi => by
    by_contra hne; exact Set.disjoint_left.mp ((seq k).disjA hne) hi (hmemA k x)
  have huniqB : ∀ (k : ℕ) (y : B) (i : Fin (seq k).n), y ∈ ((seq k).cellB i).1 → i = idxB k y := fun k y i hi => by
    by_contra hne; exact Set.disjoint_left.mp ((seq k).disjB hne) hi (hmemB k y)
  have hprojA : ∀ (k : ℕ) (x : A), proj k (idxA (k + 1) x) = idxA k x := fun k x =>
    huniqA k x _ ((hseq k).1 (idxA (k + 1) x) (hmemA (k + 1) x))
  have hprojB : ∀ (k : ℕ) (y : B), proj k (idxB (k + 1) y) = idxB k y := fun k y =>
    huniqB k y _ ((hseq k).2.1 (idxB (k + 1) y) (hmemB (k + 1) y))
  -- Nested intersections of partner cells are nonempty singletons!
  have hantiB : ∀ x : A, Antitone (fun k => ((seq k).cellB (idxA k x)).1) := fun x =>
    antitone_nat_of_succ_le fun k => by
      have h : ((seq (k + 1)).cellB (idxA (k + 1) x)).1 ⊆ ((seq k).cellB (proj k (idxA (k + 1) x))).1 :=
        (hseq k).2.1 (idxA (k + 1) x)
      rwa [hprojA k x] at h
  have hantiA : ∀ y : B, Antitone (fun k => ((seq k).cellA (idxB k y)).1) := fun y =>
    antitone_nat_of_succ_le fun k => by
      have h : ((seq (k + 1)).cellA (idxB (k + 1) y)).1 ⊆ ((seq k).cellA (proj k (idxB (k + 1) y))).1 :=
        (hseq k).1 (idxB (k + 1) y)
      rwa [hprojB k y] at h
  have hne_interB : ∀ x : A, (⋂ k, ((seq k).cellB (idxA k x)).1).Nonempty := fun x =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => ((seq k).cellB (idxA k x)).1)
      (fun k => hantiB x (Nat.le_succ k))
      (fun k => (seq k).neB (idxA k x))
      (((seq 0).cellB (idxA 0 x)).2.isClosed.isCompact)
      (fun k => ((seq k).cellB (idxA k x)).2.isClosed)
  have hne_interA : ∀ y : B, (⋂ k, ((seq k).cellA (idxB k y)).1).Nonempty := fun y =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => ((seq k).cellA (idxB k y)).1)
      (fun k => hantiA y (Nat.le_succ k))
      (fun k => (seq k).neA (idxB k y))
      (((seq 0).cellA (idxB 0 y)).2.isClosed.isCompact)
      (fun k => ((seq k).cellA (idxB k y)).2.isClosed)
  let fFun (x : A) : B := Classical.choose (hne_interB x)
  let gFun (y : B) : A := Classical.choose (hne_interA y)
  have hf_mem : ∀ (x : A) (k : ℕ), fFun x ∈ ((seq k).cellB (idxA k x)).1 := fun x k =>
    Set.mem_iInter.mp (Classical.choose_spec (hne_interB x)) k
  have hg_mem : ∀ (y : B) (k : ℕ), gFun y ∈ ((seq k).cellA (idxB k y)).1 := fun y k =>
    Set.mem_iInter.mp (Classical.choose_spec (hne_interA y)) k
  have hgf : ∀ x : A, gFun (fFun x) = x := fun x => by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hidx : idxB (k + 1) (fFun x) = idxA (k + 1) x :=
      (huniqB (k + 1) (fFun x) (idxA (k + 1) x) (hf_mem x (k + 1))).symm
    have hg1 : gFun (fFun x) ∈ ((seq (k + 1)).cellA (idxA (k + 1) x)).1 := by
      rw [← hidx]; exact hg_mem (fFun x) (k + 1)
    have hd := (hseq k).2.2.1 (idxA (k + 1) x) (gFun (fFun x)) hg1 x (hmemA (k + 1) x)
    have h1k : 1 / (k + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hk
      linarith
    exact (hd.trans h1k).le
  have hfg : ∀ y : B, fFun (gFun y) = y := fun y => by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hidx : idxA (k + 1) (gFun y) = idxB (k + 1) y :=
      (huniqA (k + 1) (gFun y) (idxB (k + 1) y) (hg_mem y (k + 1))).symm
    have hf1 : fFun (gFun y) ∈ ((seq (k + 1)).cellB (idxB (k + 1) y)).1 := by
      rw [← hidx]; exact hf_mem (gFun y) (k + 1)
    have hd := (hseq k).2.2.2 (idxB (k + 1) y) (fFun (gFun y)) hf1 y (hmemB (k + 1) y)
    have h1k : 1 / (k + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hk
      linarith
    exact (hd.trans h1k).le
  have hf_cont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have h1k : 1 / (k + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hk]
    have hopen : IsOpen ((seq (k + 1)).cellA (idxA (k + 1) x)).1 :=
      ((seq (k + 1)).cellA (idxA (k + 1) x)).2.isOpen
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x (hmemA (k + 1) x)
    refine ⟨δ, hδ, fun x' hx' => ?_⟩
    have hmem' : x' ∈ ((seq (k + 1)).cellA (idxA (k + 1) x)).1 := hball hx'
    have hidx' : idxA (k + 1) x' = idxA (k + 1) x :=
      (huniqA (k + 1) x' (idxA (k + 1) x) hmem').symm
    have hf' : fFun x' ∈ ((seq (k + 1)).cellB (idxA (k + 1) x)).1 := by
      rw [← hidx']; exact hf_mem x' (k + 1)
    exact ((hseq k).2.2.2 (idxA (k + 1) x) (fFun x') hf' (fFun x) (hf_mem x (k + 1))).trans h1k
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have h1k : 1 / (k + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hk]
    have hopen : IsOpen ((seq (k + 1)).cellB (idxB (k + 1) y)).1 :=
      ((seq (k + 1)).cellB (idxB (k + 1) y)).2.isOpen
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen y (hmemB (k + 1) y)
    refine ⟨δ, hδ, fun y' hy' => ?_⟩
    have hmem' : y' ∈ ((seq (k + 1)).cellB (idxB (k + 1) y)).1 := hball hy'
    have hidx' : idxB (k + 1) y' = idxB (k + 1) y :=
      (huniqB (k + 1) y' (idxB (k + 1) y) hmem').symm
    have hg' : gFun y' ∈ ((seq (k + 1)).cellA (idxB (k + 1) y)).1 := by
      rw [← hidx']; exact hg_mem y' (k + 1)
    exact ((hseq k).2.2.1 (idxB (k + 1) y) (gFun y') hg' (gFun y) (hg_mem y (k + 1))).trans h1k
  let f : A ≃ₜ B :=
    { toFun := fFun, invFun := gFun, left_inv := hgf, right_inv := hfg,
      continuous_toFun := hf_cont, continuous_invFun := hg_cont }
  refine ⟨f, fun U => ?_⟩
  -- Every clopen `U ⊆ A` is a finite union of cells at sufficiently fine stage `k + 1`!
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_disjoint_isClosed U.2.isClosed U.2.isOpen.isClosed_compl
    disjoint_compl_right
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have h1k : 1 / (k + 1 : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hk]
  let S : Finset (Fin (seq (k + 1)).n) :=
    Finset.univ.filter fun i => ((seq (k + 1)).cellA i).1 ⊆ U.1
  have hUeq : (⋃ i ∈ S, ((seq (k + 1)).cellA i).1) = U.1 := by
    ext x; simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hsub, hx⟩; exact hsub hx
    · intro hxU
      refine ⟨idxA (k + 1) x, fun x' hx' => ?_, hmemA (k + 1) x⟩
      by_contra hnot
      have h1 := hsep x hxU x' hnot
      have h2 := (hseq k).2.2.1 (idxA (k + 1) x) x (hmemA (k + 1) x) x' hx'
      linarith
  have hfUeq : (⋃ i ∈ S, ((seq (k + 1)).cellB i).1) = f '' U.1 := by
    ext y; simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, hiS, hy⟩
      refine ⟨gFun y, ?_, hfg y⟩
      have hidx : idxB (k + 1) y = i := (huniqB (k + 1) y i hy).symm
      have hg : gFun y ∈ ((seq (k + 1)).cellA i).1 := by rw [← hidx]; exact hg_mem y (k + 1)
      exact (Finset.mem_filter.mp hiS).2 hg
    · rintro ⟨x, hxU, rfl⟩
      rw [← hUeq, Set.mem_iUnion] at hxU
      obtain ⟨i, hi⟩ := hxU
      obtain ⟨hiS, hxA⟩ := Set.mem_iUnion.mp hi
      have hidx : idxA (k + 1) x = i := (huniqA (k + 1) x i hxA).symm
      exact ⟨i, hiS, by rw [← hidx]; exact hf_mem x (k + 1)⟩
  have hpwA : Set.PairwiseDisjoint (S : Set _) (fun i => ((seq (k + 1)).cellA i).1) :=
    fun i _ j _ hne => (seq (k + 1)).disjA hne
  have hpwB : Set.PairwiseDisjoint (S : Set _) (fun i => ((seq (k + 1)).cellB i).1) :=
    fun i _ j _ hne => (seq (k + 1)).disjB hne
  have hsumA := μ.sum_biUnion S (seq (k + 1)).cellA hpwA
  have hsumB := ν.sum_biUnion S (seq (k + 1)).cellB hpwB
  rw [μ.val_eq_of_eq _ U.2 hUeq] at hsumA
  rw [ν.val_eq_of_eq _ ⟨f.isClosedMap _ U.2.isClosed, f.isOpenMap _ U.2.isOpen⟩ hfUeq] at hsumB
  rw [hsumA, hsumB]
  exact Finset.sum_congr rfl fun i _ => ((seq (k + 1)).charge_eq i).symm

end BaireCompletion
end Paper3
