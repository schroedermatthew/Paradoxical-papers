import Paper3.AssemblyPieces

/-!
# Paper 3, §8.2: Clopen vector integration and double-counting across colored pieces
-/

noncomputable section
open Classical Filter Topology
open Paper3.BaireCompletion

namespace Paper3
namespace Assembly

section ColorGraphOfPiecesProps

variable {X ι PIdx : Type*} [TopologicalSpace X] [Fintype PIdx] {d : ℕ}
variable (side : X → Bool) (side_lc : IsLocallyConstant side)
variable (M : ι → NamedMatching X) (hFor : IsForestFamily M)
variable (hM0 : ∀ i, (M i).dom.1 ⊆ {x | side x = false})
variable (hM1 : ∀ i, (M i).rng.1 ⊆ {x | side x = true})
variable (pieces : PIdx → ColoredPiece M d)
variable (hdisj_dom : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).col = (pieces p₂).col →
  Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1)
variable (hdisj_rng : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).col = (pieces p₂).col →
  Disjoint (pieces p₁).rng.1 (pieces p₂).rng.1)
variable (hdisj_same : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).idx = (pieces p₂).idx →
  Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1)

/-! ### 4. Clopen integration and §8.2 double-counting -/

/-- Integral of a locally constant `ℕ`-valued function on a compact space against a
`ℚ`-vector-valued clopen charge `μ`. -/
def clopenIntegral {Y Γ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A : {S : Set Y // IsClopen S})
    (f : Y → ℕ) (hf : IsLocallyConstant f) : Γ :=
  let vals : Finset ℕ := (hf.range_finite).toFinset
  ∑ n ∈ vals, (n : ℚ) • μ.val ⟨A.1 ∩ (f ⁻¹' {n}), A.2.inter (hf.isClopen_fiber n)⟩

theorem clopenIntegral_eq_of_finset {Y Γ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A : {S : Set Y // IsClopen S})
    (f : Y → ℕ) (hf : IsLocallyConstant f) (S : Finset ℕ) (hS : ∀ x ∈ A.1, f x ∈ S) :
    clopenIntegral μ A f hf =
      ∑ n ∈ S, (n : ℚ) • μ.val ⟨A.1 ∩ (f ⁻¹' {n}), A.2.inter (hf.isClopen_fiber n)⟩ := by
  unfold clopenIntegral
  let vals := hf.range_finite.toFinset
  have h1 : ∀ n, n ∉ vals → A.1 ∩ (f ⁻¹' {n}) = ∅ := fun n hn => by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, rfl⟩; exact hn ((Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩)
  have h2 : ∀ n, n ∉ S → A.1 ∩ (f ⁻¹' {n}) = ∅ := fun n hn => by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxA, rfl⟩; exact hn (hS x hxA)
  trans ∑ n ∈ vals ∪ S, (n : ℚ) • μ.val ⟨A.1 ∩ (f ⁻¹' {n}), A.2.inter (hf.isClopen_fiber n)⟩
  · refine Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_
    rw [μ.val_eq_of_eq _ isClopen_empty (h1 n hn), μ.empty, smul_zero]
  · symm
    refine Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_
    rw [μ.val_eq_of_eq _ isClopen_empty (h2 n hn), μ.empty, smul_zero]

theorem clopenIntegral_const {Y Γ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A : {S : Set Y // IsClopen S})
    (k : ℕ) (f : Y → ℕ) (hf : IsLocallyConstant f) (hfk : ∀ x ∈ A.1, f x = k) :
    clopenIntegral μ A f hf = (k : ℚ) • μ.val A := by
  rw [clopenIntegral_eq_of_finset μ A f hf {k} (fun x hx => by simp [hfk x hx]), Finset.sum_singleton]
  congr 1
  exact μ.val_congr (by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hfk x h⟩⟩)

theorem clopenIntegral_add {Y Γ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A : {S : Set Y // IsClopen S})
    (f₁ f₂ : Y → ℕ) (hf₁ : IsLocallyConstant f₁) (hf₂ : IsLocallyConstant f₂) :
    clopenIntegral μ A (fun y => f₁ y + f₂ y) (hf₁.add hf₂) =
      clopenIntegral μ A f₁ hf₁ + clopenIntegral μ A f₂ hf₂ := by
  let S₁ := hf₁.range_finite.toFinset
  let S₂ := hf₂.range_finite.toFinset
  let Ssum := (S₁ ×ˢ S₂).image fun p : ℕ × ℕ => p.1 + p.2
  let cell (a b : ℕ) : {S : Set Y // IsClopen S} :=
    ⟨A.1 ∩ (f₁ ⁻¹' {a}) ∩ (f₂ ⁻¹' {b}), (A.2.inter (hf₁.isClopen_fiber a)).inter (hf₂.isClopen_fiber b)⟩
  have hpart1 : ∀ a : ℕ, μ.val ⟨A.1 ∩ (f₁ ⁻¹' {a}), A.2.inter (hf₁.isClopen_fiber a)⟩ =
      ∑ b ∈ S₂, μ.val (cell a b) := fun a => by
    rw [← μ.sum_biUnion S₂ (fun b => cell a b) (fun b₁ _ b₂ _ hne =>
      Set.disjoint_left.mpr fun x h1 h2 => hne (h1.2.symm.trans h2.2))]
    refine μ.val_congr (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, cell]
      exact ⟨fun ⟨hxA, hx1⟩ => ⟨f₂ x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, ⟨hxA, hx1⟩, rfl⟩,
        fun ⟨_, _, ⟨hxA, hx1⟩, _⟩ => ⟨hxA, hx1⟩⟩)
  have hpart2 : ∀ b : ℕ, μ.val ⟨A.1 ∩ (f₂ ⁻¹' {b}), A.2.inter (hf₂.isClopen_fiber b)⟩ =
      ∑ a ∈ S₁, μ.val (cell a b) := fun b => by
    rw [← μ.sum_biUnion S₁ (fun a => cell a b) (fun a₁ _ a₂ _ hne =>
      Set.disjoint_left.mpr fun x h1 h2 => hne (h1.1.2.symm.trans h2.1.2))]
    refine μ.val_congr (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, cell]
      exact ⟨fun ⟨hxA, hx2⟩ => ⟨f₁ x, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, ⟨hxA, rfl⟩, hx2⟩,
        fun ⟨_, _, ⟨hxA, _⟩, hx2⟩ => ⟨hxA, hx2⟩⟩)
  have hpartSum : ∀ n : ℕ, μ.val ⟨A.1 ∩ ((fun y => f₁ y + f₂ y) ⁻¹' {n}), A.2.inter ((hf₁.add hf₂).isClopen_fiber n)⟩ =
      ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = n), μ.val (cell p.1 p.2) := fun n => by
    rw [← μ.sum_biUnion _ (fun p : ℕ × ℕ => cell p.1 p.2) (fun p₁ _ p₂ _ hne =>
      Set.disjoint_left.mpr fun x h1 h2 => hne (Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.symm.trans h2.2)))]
    refine μ.val_congr (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_product, cell]
      exact ⟨fun ⟨hxA, hsum⟩ => ⟨(f₁ x, f₂ x), ⟨⟨(Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩,
        (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩⟩, hsum⟩, ⟨hxA, rfl⟩, rfl⟩,
        fun ⟨⟨a, b⟩, ⟨_, hsum⟩, ⟨hxA, hx1⟩, hx2⟩ => ⟨hxA, by rw [hx1, hx2]; exact hsum⟩⟩)
  rw [clopenIntegral_eq_of_finset μ A (fun y => f₁ y + f₂ y) (hf₁.add hf₂) Ssum (fun x _ =>
    Finset.mem_image.mpr ⟨(f₁ x, f₂ x), Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩, (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩⟩, rfl⟩)]
  unfold clopenIntegral
  simp_rw [hpartSum, hpart1, hpart2, Finset.smul_sum]
  have hL : (∑ n ∈ Ssum, ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = n), (n : ℚ) • μ.val (cell p.1 p.2)) =
      ∑ p ∈ S₁ ×ˢ S₂, ((p.1 + p.2 : ℕ) : ℚ) • μ.val (cell p.1 p.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Ssum)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hL]
  have hR1 : (∑ a ∈ S₁, ∑ b ∈ S₂, (a : ℚ) • μ.val (cell a b)) =
      ∑ p ∈ S₁ ×ˢ S₂, (p.1 : ℚ) • μ.val (cell p.1 p.2) :=
    (Finset.sum_product S₁ S₂ (fun p => (p.1 : ℚ) • μ.val (cell p.1 p.2))).symm
  have hR2 : (∑ b ∈ S₂, ∑ a ∈ S₁, (b : ℚ) • μ.val (cell a b)) =
      ∑ p ∈ S₁ ×ˢ S₂, (p.2 : ℚ) • μ.val (cell p.1 p.2) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_product S₁ S₂ (fun p => (p.2 : ℚ) • μ.val (cell p.1 p.2))).symm
  rw [hR1, hR2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_add, add_smul]

theorem clopenIntegral_congr {Y Γ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A : {S : Set Y // IsClopen S})
    {f₁ f₂ : Y → ℕ} (hf₁ : IsLocallyConstant f₁) (hf₂ : IsLocallyConstant f₂)
    (heq : ∀ y, f₁ y = f₂ y) :
    clopenIntegral μ A f₁ hf₁ = clopenIntegral μ A f₂ hf₂ := by
  have hfun : f₁ = f₂ := funext heq
  subst hfun; rfl

theorem isLocallyConstant_sum_finset {Y ι' : Type*} [TopologicalSpace Y]
    (s : Finset ι') (f : ι' → Y → ℕ) (hf : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty =>
    have hEq : (fun y : Y => ∑ i ∈ (∅ : Finset ι'), f i y) = Function.const Y 0 := by funext _; simp
    rw [hEq]; exact IsLocallyConstant.const 0
  | insert a s ha ih =>
    have hEq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y :=
      funext fun y => Finset.sum_insert ha
    rw [hEq]; exact (hf a).add ih

theorem clopenIntegral_sum_finset {Y Γ ι' : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A : {S : Set Y // IsClopen S})
    (s : Finset ι') (f : ι' → Y → ℕ) (hf : ∀ i, IsLocallyConstant (f i)) :
    clopenIntegral μ A (fun y => ∑ i ∈ s, f i y) (isLocallyConstant_sum_finset s f hf) =
      ∑ i ∈ s, clopenIntegral μ A (f i) (hf i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (clopenIntegral_const μ A 0 _ _ (fun _ _ => Finset.sum_empty)).trans (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    refine (clopenIntegral_congr μ A _ ((hf a).add (isLocallyConstant_sum_finset s f hf))
      (fun y => Finset.sum_insert ha)).trans ?_
    exact clopenIntegral_add μ A (f a) (fun y => ∑ i ∈ s, f i y) (hf a)
      (isLocallyConstant_sum_finset s f hf)

theorem clopenIntegral_biUnion {Y Γ ι' : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (s : Finset ι')
    (A : ι' → {S : Set Y // IsClopen S})
    (hdisj : Set.PairwiseDisjoint (s : Set ι') (fun i => (A i).1))
    (f : Y → ℕ) (hf : IsLocallyConstant f) :
    clopenIntegral μ ⟨⋃ i ∈ s, (A i).1, isClopen_biUnion_finset fun i _ => (A i).2⟩ f hf =
      ∑ i ∈ s, clopenIntegral μ (A i) f hf := by
  unfold clopenIntegral
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  have hdisj' : Set.PairwiseDisjoint (s : Set ι') (fun i => (A i).1 ∩ (f ⁻¹' {n})) :=
    fun i hi j hj hne => (hdisj hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [← μ.sum_biUnion s (fun i => ⟨(A i).1 ∩ (f ⁻¹' {n}), (A i).2.inter (hf.isClopen_fiber n)⟩) hdisj']
  exact μ.val_congr (by
    ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨i, hi, hy⟩, hfy⟩ => ⟨i, hi, hy, hfy⟩, fun ⟨i, hi, hy, hfy⟩ => ⟨⟨i, hi, hy⟩, hfy⟩⟩)

theorem clopenIntegral_union_disjoint {Y Γ : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup Γ] [Module ℚ Γ] (μ : ClopenCharge Y Γ) (A B : {S : Set Y // IsClopen S})
    (hdisj : Disjoint A.1 B.1) (f : Y → ℕ) (hf : IsLocallyConstant f) :
    clopenIntegral μ ⟨A.1 ∪ B.1, A.2.union B.2⟩ f hf =
      clopenIntegral μ A f hf + clopenIntegral μ B f hf := by
  unfold clopenIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← smul_add]
  congr 1
  have hdisj' : Disjoint (A.1 ∩ (f ⁻¹' {n})) (B.1 ∩ (f ⁻¹' {n})) :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  rw [← μ.add_disjoint ⟨A.1 ∩ (f ⁻¹' {n}), A.2.inter (hf.isClopen_fiber n)⟩
    ⟨B.1 ∩ (f ⁻¹' {n}), B.2.inter (hf.isClopen_fiber n)⟩ hdisj']
  exact μ.val_congr (by ext x; simp [Set.union_inter_distrib_right])

/-- **§8.2 Double-counting master lemma** for `colorGraphOfPieces`:
For any locally constant `k`-copy perfect load `ℓ` on `G`,
`k • (μ(side 0) - μ(side 1))` equals the sum over all pieces `p` of the charge-discrepancy
integral `∫_{p.dom} ℓ(·, p.col) dμ - ∫_{p.rng} ℓ(·, p.col) dμ`. -/
theorem colorGraphOfPieces_double_count [CompactSpace X] {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ]
    (μ : ClopenCharge X Γ)
    {k : ℕ} (ℓ : X → Fin (d + 1) → ℕ)
    (hvalid : (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ)
    (hperf : ∀ x, ∑ c : Fin (d + 1), ℓ x c = k) :
    let G := colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
    (k : ℚ) • (μ.val ⟨G.sideSet false, G.isClopen_sideSet false⟩ -
      μ.val ⟨G.sideSet true, G.isClopen_sideSet true⟩) =
    ∑ p : PIdx,
      (clopenIntegral μ (pieces p).dom (fun x => ℓ x (pieces p).col) (hlc.comp (· (pieces p).col)) -
       clopenIntegral μ (pieces p).rng (fun y => ℓ y (pieces p).col) (hlc.comp (· (pieces p).col))) := by
  intro G
  have hlc_c : ∀ c : Fin (d + 1), IsLocallyConstant (fun x => ℓ x c) := fun c => hlc.comp (· c)
  have hS0 : (k : ℚ) • μ.val ⟨G.sideSet false, G.isClopen_sideSet false⟩ =
      ∑ p : PIdx, clopenIntegral μ (pieces p).dom (fun x => ℓ x (pieces p).col) (hlc_c (pieces p).col) := by
    rw [← clopenIntegral_const μ ⟨G.sideSet false, G.isClopen_sideSet false⟩ k
      (fun x => ∑ c : Fin (d + 1), ℓ x c) (isLocallyConstant_sum_finset Finset.univ (fun c x => ℓ x c) hlc_c)
      (fun x _ => hperf x)]
    rw [clopenIntegral_sum_finset μ ⟨G.sideSet false, G.isClopen_sideSet false⟩
      Finset.univ (fun c x => ℓ x c) hlc_c]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : PIdx => (pieces p).col) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    let Fc := Finset.univ.filter fun p : PIdx => (pieces p).col = c
    let Ac : {S : Set X // IsClopen S} := ⟨⋃ p ∈ Fc, (pieces p).dom.1, isClopen_biUnion_finset fun p _ => (pieces p).dom.2⟩
    have hAc_sub : Ac.1 ⊆ G.sideSet false := fun x hx => by
      rcases Set.mem_iUnion₂.mp hx with ⟨p, _, hxp⟩
      exact hM0 (pieces p).idx ((pieces p).sub_dom hxp)
    have hzero_out : ∀ x ∈ G.sideSet false \ Ac.1, ℓ x c = 0 := fun x ⟨hx0, hnotA⟩ => by
      apply hvalid.off x c
      intro hact
      obtain ⟨p, hpc, hdom | hrng⟩ := (colorGraphOfPieces_active_iff ..).mp hact
      · exact hnotA (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, hdom⟩)
      · have h1 := hM1 _ ((pieces p).rng_sub hrng)
        change side x = false at hx0; change side x = true at h1
        rw [hx0] at h1; cases h1
    have hsplit : clopenIntegral μ ⟨G.sideSet false, G.isClopen_sideSet false⟩ (fun x => ℓ x c) (hlc_c c) =
        clopenIntegral μ Ac (fun x => ℓ x c) (hlc_c c) := by
      have hun : Ac.1 ∪ (G.sideSet false \ Ac.1) = G.sideSet false := Set.union_sdiff_cancel hAc_sub
      have hUeq : (⟨G.sideSet false, G.isClopen_sideSet false⟩ : {S : Set X // IsClopen S}) =
          ⟨Ac.1 ∪ (G.sideSet false \ Ac.1), Ac.2.union ((G.isClopen_sideSet false).diff Ac.2)⟩ :=
        Subtype.ext hun.symm
      rw [hUeq, clopenIntegral_union_disjoint μ Ac
        ⟨G.sideSet false \ Ac.1, (G.isClopen_sideSet false).diff Ac.2⟩ disjoint_sdiff_self_right,
        clopenIntegral_const μ ⟨G.sideSet false \ Ac.1, (G.isClopen_sideSet false).diff Ac.2⟩ 0
          (fun x => ℓ x c) (hlc_c c) hzero_out]
      simp
    rw [hsplit, clopenIntegral_biUnion μ Fc (fun p => (pieces p).dom)
      (fun p₁ hp₁ p₂ hp₂ hne => hdisj_dom p₁ p₂ hne ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  have hS1 : (k : ℚ) • μ.val ⟨G.sideSet true, G.isClopen_sideSet true⟩ =
      ∑ p : PIdx, clopenIntegral μ (pieces p).rng (fun y => ℓ y (pieces p).col) (hlc_c (pieces p).col) := by
    rw [← clopenIntegral_const μ ⟨G.sideSet true, G.isClopen_sideSet true⟩ k
      (fun x => ∑ c : Fin (d + 1), ℓ x c) (isLocallyConstant_sum_finset Finset.univ (fun c x => ℓ x c) hlc_c)
      (fun x _ => hperf x)]
    rw [clopenIntegral_sum_finset μ ⟨G.sideSet true, G.isClopen_sideSet true⟩
      Finset.univ (fun c x => ℓ x c) hlc_c]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : PIdx => (pieces p).col) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    let Fc := Finset.univ.filter fun p : PIdx => (pieces p).col = c
    let Bc : {S : Set X // IsClopen S} := ⟨⋃ p ∈ Fc, (pieces p).rng.1, isClopen_biUnion_finset fun p _ => (pieces p).rng.2⟩
    have hBc_sub : Bc.1 ⊆ G.sideSet true := fun y hy => by
      rcases Set.mem_iUnion₂.mp hy with ⟨p, _, hyp⟩
      exact hM1 (pieces p).idx ((pieces p).rng_sub hyp)
    have hzero_out : ∀ y ∈ G.sideSet true \ Bc.1, ℓ y c = 0 := fun y ⟨hy1, hnotB⟩ => by
      apply hvalid.off y c
      intro hact
      obtain ⟨p, hpc, hdom | hrng⟩ := (colorGraphOfPieces_active_iff ..).mp hact
      · have h0 := hM0 _ ((pieces p).sub_dom hdom)
        change side y = true at hy1; change side y = false at h0
        rw [hy1] at h0; cases h0
      · exact hnotB (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, hrng⟩)
    have hsplit : clopenIntegral μ ⟨G.sideSet true, G.isClopen_sideSet true⟩ (fun y => ℓ y c) (hlc_c c) =
        clopenIntegral μ Bc (fun y => ℓ y c) (hlc_c c) := by
      have hun : Bc.1 ∪ (G.sideSet true \ Bc.1) = G.sideSet true := Set.union_sdiff_cancel hBc_sub
      have hUeq : (⟨G.sideSet true, G.isClopen_sideSet true⟩ : {S : Set X // IsClopen S}) =
          ⟨Bc.1 ∪ (G.sideSet true \ Bc.1), Bc.2.union ((G.isClopen_sideSet true).diff Bc.2)⟩ :=
        Subtype.ext hun.symm
      rw [hUeq, clopenIntegral_union_disjoint μ Bc
        ⟨G.sideSet true \ Bc.1, (G.isClopen_sideSet true).diff Bc.2⟩ disjoint_sdiff_self_right,
        clopenIntegral_const μ ⟨G.sideSet true \ Bc.1, (G.isClopen_sideSet true).diff Bc.2⟩ 0
          (fun y => ℓ y c) (hlc_c c) hzero_out]
      simp
    rw [hsplit, clopenIntegral_biUnion μ Fc (fun p => (pieces p).rng)
      (fun p₁ hp₁ p₂ hp₂ hne => hdisj_rng p₁ p₂ hne ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [smul_sub, hS0, hS1, Finset.sum_sub_distrib]

/-- Piece integral difference vanishes when the piece's underlying matching preserves `μ` on
every clopen subset of `p.dom.1`. -/
theorem piece_integral_diff_eq_zero_of_preserves_dom [CompactSpace X] {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ]
    (μ : ClopenCharge X Γ)
    (ℓ : X → Fin (d + 1) → ℕ)
    (hvalid : (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ) (p : PIdx)
    (hpres : ∀ U : {S : Set (M (pieces p).idx).dom.1 // IsClopen S},
      Subtype.val '' U.1 ⊆ (pieces p).dom.1 →
      (μ.restrict (M (pieces p).idx).rng.1 (M (pieces p).idx).rng.2).val
        ⟨(M (pieces p).idx).equiv '' U.1,
          ⟨(M (pieces p).idx).equiv.isClosedMap _ U.2.isClosed,
           (M (pieces p).idx).equiv.isOpenMap _ U.2.isOpen⟩⟩ =
      (μ.restrict (M (pieces p).idx).dom.1 (M (pieces p).idx).dom.2).val U) :
    clopenIntegral μ (pieces p).dom (fun x => ℓ x (pieces p).col) (hlc.comp (· (pieces p).col)) -
      clopenIntegral μ (pieces p).rng (fun y => ℓ y (pieces p).col) (hlc.comp (· (pieces p).col)) = 0 := by
  let G := colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
  have hlc_c : IsLocallyConstant (fun x => ℓ x (pieces p).col) := hlc.comp (· (pieces p).col)
  unfold clopenIntegral
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← smul_sub]
  have hUcl : IsClopen (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
      Set (M (pieces p).idx).dom.1) :=
    ((pieces p).dom.2.inter (hlc_c.isClopen_fiber n)).preimage continuous_subtypeVal
  have hL : Subtype.val '' ((M (pieces p).idx).equiv ''
      (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
        Set (M (pieces p).idx).dom.1)) =
      (pieces p).rng.1 ∩ (fun y => ℓ y (pieces p).col) ⁻¹' {n} := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Subtype.exists]
    constructor
    · rintro ⟨y', hy', ⟨x, hxD, ⟨hxp, hxn⟩, hfx⟩, rfl⟩
      have hy'eq : y' = ((M (pieces p).idx).equiv ⟨x, hxD⟩).1 := (congrArg Subtype.val hfx).symm
      have hturn : G.turn (pieces p).col x = y' := by
        rw [hy'eq]; exact colorGraphOfPieces_turn_dom side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hxp
      have hact : x ∈ G.active (pieces p).col :=
        (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same _ _).mpr
          ⟨p, rfl, Or.inl hxp⟩
      refine ⟨hy'eq ▸ (pieces p).apply_mem_rng hxp, ?_⟩
      rw [← hturn, hvalid.symm x (pieces p).col hact, hxn]
    · rintro ⟨hyp, hyn⟩
      let x := ((M (pieces p).idx).equiv.symm ⟨y, (pieces p).rng_sub hyp⟩).1
      have hxp : x ∈ (pieces p).dom.1 := (pieces p).symm_mem_dom hyp
      have hxD : x ∈ (M (pieces p).idx).dom.1 := (pieces p).sub_dom hxp
      have hturn : G.turn (pieces p).col y = x :=
        colorGraphOfPieces_turn_rng side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hyp
      have hact : y ∈ G.active (pieces p).col :=
        (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same _ _).mpr
          ⟨p, rfl, Or.inr hyp⟩
      have hxn : ℓ x (pieces p).col = n := by
        rw [← hturn, hvalid.symm y (pieces p).col hact, hyn]
      exact ⟨y, (pieces p).rng_sub hyp, ⟨x, hxD, ⟨hxp, hxn⟩,
        (M (pieces p).idx).equiv.apply_symm_apply ⟨y, (pieces p).rng_sub hyp⟩⟩, rfl⟩
  have hR : Subtype.val '' (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
      Set (M (pieces p).idx).dom.1) = (pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n} := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hax⟩ => hax ▸ ha, fun hx => ⟨x, (pieces p).sub_dom hx.1, hx, rfl⟩⟩
  have hEq : μ.val ⟨(pieces p).rng.1 ∩ (fun y => ℓ y (pieces p).col) ⁻¹' {n},
      (pieces p).rng.2.inter (hlc_c.isClopen_fiber n)⟩ =
      μ.val ⟨(pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n},
      (pieces p).dom.2.inter (hlc_c.isClopen_fiber n)⟩ := by
    have hp := hpres ⟨_, hUcl⟩ (by rw [hR]; exact Set.inter_subset_left)
    exact (μ.val_congr hL.symm).trans (hp.trans (μ.val_congr hR))
  rw [hEq, sub_self, smul_zero]

/-- Piece integral difference for a piece whose matching preserves `μ - w · δ_{x₀}` (with `x₀ ∈ p.dom`)
equals `(ℓ x₀ p.col : ℚ) • w` (§8.2)! -/
theorem piece_integral_diff_of_subPointMass [CompactSpace X] {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ]
    (μ : ClopenCharge X Γ)
    (ℓ : X → Fin (d + 1) → ℕ)
    (hvalid : (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ) (p : PIdx) (x₀ : X) (hx₀ : x₀ ∈ (pieces p).dom.1) (w : Γ)
    (hpres : ((μ.restrict (M (pieces p).idx).dom.1 (M (pieces p).idx).dom.2).subPointMass
        ⟨x₀, (pieces p).sub_dom hx₀⟩ w).Preserves
      (μ.restrict (M (pieces p).idx).rng.1 (M (pieces p).idx).rng.2) (M (pieces p).idx).equiv) :
    clopenIntegral μ (pieces p).dom (fun x => ℓ x (pieces p).col) (hlc.comp (· (pieces p).col)) -
      clopenIntegral μ (pieces p).rng (fun y => ℓ y (pieces p).col) (hlc.comp (· (pieces p).col)) =
      (ℓ x₀ (pieces p).col : ℚ) • w := by
  let G := colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
  have hlc_c : IsLocallyConstant (fun x => ℓ x (pieces p).col) := hlc.comp (· (pieces p).col)
  have hLR : ∀ n : ℕ,
      Subtype.val '' ((M (pieces p).idx).equiv ''
        (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
          Set (M (pieces p).idx).dom.1)) =
        (pieces p).rng.1 ∩ (fun y => ℓ y (pieces p).col) ⁻¹' {n} ∧
      Subtype.val '' (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
        Set (M (pieces p).idx).dom.1) =
        (pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n} := fun n => by
    constructor
    · ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Subtype.exists]
      constructor
      · rintro ⟨y', hy', ⟨x, hxD, ⟨hxp, hxn⟩, hfx⟩, rfl⟩
        have hy'eq : y' = ((M (pieces p).idx).equiv ⟨x, hxD⟩).1 := (congrArg Subtype.val hfx).symm
        have hturn : G.turn (pieces p).col x = y' := by
          rw [hy'eq]; exact colorGraphOfPieces_turn_dom side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hxp
        have hact : x ∈ G.active (pieces p).col :=
          (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same _ _).mpr
            ⟨p, rfl, Or.inl hxp⟩
        refine ⟨hy'eq ▸ (pieces p).apply_mem_rng hxp, ?_⟩
        rw [← hturn, hvalid.symm x (pieces p).col hact, hxn]
      · rintro ⟨hyp, hyn⟩
        let x := ((M (pieces p).idx).equiv.symm ⟨y, (pieces p).rng_sub hyp⟩).1
        have hxp : x ∈ (pieces p).dom.1 := (pieces p).symm_mem_dom hyp
        have hxD : x ∈ (M (pieces p).idx).dom.1 := (pieces p).sub_dom hxp
        have hturn : G.turn (pieces p).col y = x :=
          colorGraphOfPieces_turn_rng side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hyp
        have hact : y ∈ G.active (pieces p).col :=
          (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same _ _).mpr
            ⟨p, rfl, Or.inr hyp⟩
        have hxn : ℓ x (pieces p).col = n := by
          rw [← hturn, hvalid.symm y (pieces p).col hact, hyn]
        exact ⟨y, (pieces p).rng_sub hyp, ⟨x, hxD, ⟨hxp, hxn⟩,
          (M (pieces p).idx).equiv.apply_symm_apply ⟨y, (pieces p).rng_sub hyp⟩⟩, rfl⟩
    · ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Subtype.exists]
      exact ⟨fun ⟨a, _, ha, hax⟩ => hax ▸ ha, fun hx => ⟨x, (pieces p).sub_dom hx.1, hx, rfl⟩⟩
  unfold clopenIntegral
  rw [← Finset.sum_sub_distrib]
  have hmem : ℓ x₀ (pieces p).col ∈ hlc_c.range_finite.toFinset :=
    (Set.Finite.mem_toFinset _).mpr ⟨x₀, rfl⟩
  rw [Finset.sum_eq_single (ℓ x₀ (pieces p).col)]
  · rw [← smul_sub]
    congr 1
    let n := ℓ x₀ (pieces p).col
    have hUcl : IsClopen (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
        Set (M (pieces p).idx).dom.1) :=
      ((pieces p).dom.2.inter (hlc_c.isClopen_fiber n)).preimage continuous_subtypeVal
    have hp := hpres ⟨_, hUcl⟩
    rw [ClopenCharge.subPointMass_apply] at hp
    have hx₀_in : (⟨x₀, (pieces p).sub_dom hx₀⟩ : (M (pieces p).idx).dom.1) ∈
        (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
          Set (M (pieces p).idx).dom.1) := ⟨hx₀, rfl⟩
    rw [ite_eq_left hx₀_in] at hp
    have hEq : μ.val ⟨(pieces p).rng.1 ∩ (fun y => ℓ y (pieces p).col) ⁻¹' {n},
        (pieces p).rng.2.inter (hlc_c.isClopen_fiber n)⟩ =
        μ.val ⟨(pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n},
        (pieces p).dom.2.inter (hlc_c.isClopen_fiber n)⟩ - w :=
      (μ.val_congr (hLR n).1.symm).trans (hp.trans (congrArg (· - w) (μ.val_congr (hLR n).2)))
    rw [hEq]; abel
  · intro n _ hne
    rw [← smul_sub]
    have hUcl : IsClopen (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
        Set (M (pieces p).idx).dom.1) :=
      ((pieces p).dom.2.inter (hlc_c.isClopen_fiber n)).preimage continuous_subtypeVal
    have hp := hpres ⟨_, hUcl⟩
    rw [ClopenCharge.subPointMass_apply] at hp
    have hx₀_out : (⟨x₀, (pieces p).sub_dom hx₀⟩ : (M (pieces p).idx).dom.1) ∉
        (Subtype.val ⁻¹' ((pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n}) :
          Set (M (pieces p).idx).dom.1) := fun h => hne h.2.symm
    rw [ite_eq_right hx₀_out] at hp
    have hEq : μ.val ⟨(pieces p).rng.1 ∩ (fun y => ℓ y (pieces p).col) ⁻¹' {n},
        (pieces p).rng.2.inter (hlc_c.isClopen_fiber n)⟩ =
        μ.val ⟨(pieces p).dom.1 ∩ (fun x => ℓ x (pieces p).col) ⁻¹' {n},
        (pieces p).dom.2.inter (hlc_c.isClopen_fiber n)⟩ :=
      (μ.val_congr (hLR n).1.symm).trans (hp.trans (μ.val_congr (hLR n).2))
    rw [hEq, sub_self, smul_zero]
  · intro hnot; exact (hnot hmem).elim

end ColorGraphOfPiecesProps


end Assembly
end Paper3
