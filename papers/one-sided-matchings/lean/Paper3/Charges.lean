import Paper3.ChargesPosU
import Paper3.ChargesInitT0

/-!
# Paper 3, §6.4: Bit-forcing upgrade to filling vector charges on all four partial spaces
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-! ### §6.4: Bit-forcing upgrade to filling old-edge-invariant charges -/

/-- A subset `U ⊆ FullTree spec` depends only on free bits of index `< N` (ignoring all bits `≥ N`). -/
def DependsOnlyOnBitsBefore {d : ℕ} [NeZero d] {spec : TreeSpec d}
    (N : ℕ) (U : Set (FullTree spec)) : Prop :=
  ∀ x y : FullTree spec, x.1.1 = y.1.1 → x.1.2.2 = y.1.2.2 →
    (∀ w (k : ℕ), k < N → x.1.2.1 w k = y.1.2.1 w k) →
    (x ∈ U ↔ y ∈ U)

theorem dependsOnlyOnBitsBefore_mono {d : ℕ} [NeZero d] {spec : TreeSpec d}
    {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) {U : Set (FullTree spec)}
    (hU : DependsOnlyOnBitsBefore N₁ U) : DependsOnlyOnBitsBefore N₂ U :=
  fun x y h1 h2 h3 => hU x y h1 h2 (fun w k hk => h3 w k (lt_of_lt_of_le hk h))

theorem dependsOnlyOnBitsBefore_of_bare {d : ℕ} [NeZero d] {spec : TreeSpec d}
    (P : BareRaw spec → Prop) :
    DependsOnlyOnBitsBefore 1 {x : FullTree spec | P x.1.1} :=
  fun _ _ h1 _ _ => by simp [h1]

/-- Every clopen set in `FullTree spec` depends only on finitely many free-bit indices `k < N` (§6.4). -/
theorem exists_bitBound_of_isClopen {d : ℕ} [NeZero d] {spec : TreeSpec d}
    {U : Set (FullTree spec)} (hU : IsClopen U) :
    ∃ N : ℕ, 1 ≤ N ∧ DependsOnlyOnBitsBefore N U := by
  have : CompactSpace (FullTree spec) := spec.isCantor_fullTree.compact
  -- Around each `x : FullTree spec`, find a basic open neighborhood contained in `U` or `Uᶜ`
  -- depending only on bits `< N_x`!
  have hloc : ∀ x : FullTree spec, ∃ (V : Set (FullTree spec)) (N : ℕ),
      IsOpen V ∧ x ∈ V ∧ 1 ≤ N ∧ DependsOnlyOnBitsBefore N V ∧ (V ⊆ U ∨ V ⊆ Uᶜ) := by
    intro x
    have hW : ∃ W : Set (FullTree spec), IsOpen W ∧ x ∈ W ∧ (W ⊆ U ∨ W ⊆ Uᶜ) := by
      by_cases hx : x ∈ U
      · exact ⟨U, hU.isOpen, hx, Or.inl subset_rfl⟩
      · exact ⟨Uᶜ, hU.isClosed.isOpen_compl, hx, Or.inr subset_rfl⟩
    rcases hW with ⟨W, hWopen, hxW, hWsub⟩
    rw [isOpen_induced_iff] at hWopen
    rcases hWopen with ⟨G, hGopen, rfl⟩
    have hnhds : G ∈ nhds x.1 := hGopen.mem_nhds hxW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U1, hU1, U23, hU23, hsub1⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU23
    rcases hU23 with ⟨U2, hU2, U3, hU3, hsub23⟩
    rw [nhds_pi, Filter.mem_pi'] at hU2
    rcases hU2 with ⟨I2, t2, ht2, hsubI2⟩
    have hK2 : ∀ w : I2, ∃ (K : Finset ℕ),
        {f : ℕ → Bool | ∀ k ∈ K, f k = x.1.2.1 w.1 k} ⊆ t2 w.1 := fun w => by
      have h := ht2 w.1
      rw [nhds_pi, Filter.mem_pi'] at h
      rcases h with ⟨K, s, hs, hsubK⟩
      exact ⟨K, fun f hf => hsubK fun k hk => by rw [hf k hk]; exact mem_of_mem_nhds (hs k)⟩
    let N : ℕ := max 1 ((Finset.univ : Finset I2).sup fun w => (Classical.choose (hK2 w)).sup (· + 1))
    let V2 : Set (RWord spec.Col → ℕ → Bool) :=
      {b | ∀ w : I2, ∀ k ∈ Classical.choose (hK2 w), b w.1 k = x.1.2.1 w.1 k}
    have hV2_open : IsOpen V2 := by
      have hEq : V2 = ⋂ w : I2, ⋂ k ∈ Classical.choose (hK2 w),
          {b : RWord spec.Col → ℕ → Bool | b w.1 k = x.1.2.1 w.1 k} := by
        ext b; simp [V2]
      rw [hEq]
      refine isOpen_iInter_of_finite fun w => isOpen_biInter_finset fun k _ => ?_
      exact (isOpen_discrete ({x.1.2.1 w.1 k} : Set Bool)).preimage
        ((continuous_apply k).comp (continuous_apply w.1 : Continuous (fun b : RWord spec.Col → ℕ → Bool => b w.1)))
    let V : Set (FullTree spec) :=
      Subtype.val ⁻¹' (interior U1 ×ˢ (V2 ×ˢ interior U3))
    refine ⟨V, N, (isOpen_interior.prod (hV2_open.prod isOpen_interior)).preimage continuous_subtypeVal,
      ⟨mem_interior_iff_mem_nhds.mpr hU1, fun _ _ _ => rfl, mem_interior_iff_mem_nhds.mpr hU3⟩,
      le_max_left _ _, fun y z h1 h2 h3 => ?_, ?_⟩
    · simp only [V, Set.mem_preimage, Set.mem_prod, h1, h2, and_congr_right_iff, and_congr_left_iff]
      intro _ _
      refine forall_congr' fun w => forall_congr' fun k => forall_congr' fun hk => ?_
      have hklt : k < N := by
        have h1' : k + 1 ≤ (Classical.choose (hK2 w)).sup (· + 1) := Finset.le_sup (f := (· + 1)) hk
        have h2' : (Classical.choose (hK2 w)).sup (· + 1) ≤ N :=
          (Finset.le_sup (f := fun u : I2 => (Classical.choose (hK2 u)).sup (· + 1))
            (Finset.mem_univ w)).trans (le_max_right _ _)
        omega
      rw [h3 w.1 k hklt]
    · have hVG : V ⊆ Subtype.val ⁻¹' G := fun y ⟨hy1, hy2, hy3⟩ =>
        hsub1 ⟨interior_subset hy1, hsub23 ⟨hsubI2 fun w hw => Classical.choose_spec (hK2 ⟨w, hw⟩) (hy2 ⟨w, hw⟩),
          interior_subset hy3⟩⟩
      exact hWsub.imp (hVG.trans ·) (hVG.trans ·)
  let V (x : FullTree spec) := Classical.choose (hloc x)
  let N (x : FullTree spec) := Classical.choose (Classical.choose_spec (hloc x))
  have hspec (x : FullTree spec) := Classical.choose_spec (Classical.choose_spec (hloc x))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hspec x).1)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (hspec x).2.1⟩)
  let Nmax : ℕ := max 1 (s.sup N)
  refine ⟨Nmax, le_max_left _ _, fun x y h1 h2 h3 => ?_⟩
  obtain ⟨x₀, hx₀s, hxV⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have hle : N x₀ ≤ Nmax := (Finset.le_sup hx₀s).trans (le_max_right _ _)
  have hyV : y ∈ V x₀ := ((hspec x₀).2.2.2.1 x y h1 h2 (fun w k hk => h3 w k (lt_of_lt_of_le hk hle))).mp hxV
  rcases (hspec x₀).2.2.2.2 with hsub | hsub
  · exact iff_of_true (hsub hxV) (hsub hyV)
  · exact iff_of_false (hsub hxV) (hsub hyV)

theorem forceBit_preimage_eq_of_depends {d : ℕ} [NeZero d] {spec : TreeSpec d}
    {N k : ℕ} (h1 : 1 ≤ k) (hNk : N ≤ k) (b : Bool)
    {U : Set (FullTree spec)} (hU : DependsOnlyOnBitsBefore N U) :
    spec.forceBit k b ⁻¹' U = U := by
  ext x
  simp only [Set.mem_preimage]
  apply hU (spec.forceBit k b x) x
  · funext w
    have hk0 : k ≠ 0 := by omega
    simp only [forceBit, hk0, ↓reduceIte]
    split_ifs <;> rfl
  · rfl
  · intro w m hm
    have hmk : m ≠ k := by omega
    simp only [forceBit, hmk, ↓reduceIte]
    by_cases hp : (x.1.1 w).1 = true
    · simp [hp]
    · have hf : (x.1.1 w).1 = false := Bool.eq_false_iff.mpr hp
      simp [hp, (x.2.2.2.1 w hf).1 m]

/-- **§6.4 Filling upgrade**: Given any old-edge-invariant charge `μ₀ : ClopenCharge (FullTree spec) Γ`
into a countable `ℚ`-vector space `Γ`, and a §6.1 positive-weight oracle `hpos`, produces a
**filling**, old-edge-invariant charge `μ` agreeing identically with `μ₀` on every clopen set that
depends only on bits `< 1` (in particular, all star/level/side/terminal-cell clopens!). -/
theorem upgrade_filling_charge {d : ℕ} [NeZero d] {spec : TreeSpec d}
    {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ] [Countable Γ]
    (μ₀ : ClopenCharge (FullTree spec) Γ)
    (hμ₀_inv : ∀ c : spec.Col, μ₀.Preserves μ₀ (spec.fullTurn c))
    (hpos : ∀ (O : Set (FullTree spec)) (hO : IsClopen O), O.Nonempty →
      ∃ ρ : ClopenCharge (FullTree spec) ℚ,
        (∀ c : spec.Col, ρ.Preserves ρ (spec.fullTurn c)) ∧ 0 < ρ.val ⟨O, hO⟩) :
    ∃ μ : ClopenCharge (FullTree spec) Γ,
      μ.Filling ∧
      (∀ c : spec.Col, μ.Preserves μ (spec.fullTurn c)) ∧
      (∀ U : {S : Set (FullTree spec) // IsClopen S},
        DependsOnlyOnBitsBefore 1 U.1 → μ.val U = μ₀.val U) := by
  have hC := spec.isCantor_fullTree
  have : TopologicalSpace.MetrizableSpace (FullTree spec) := hC.metrizable
  have : CompactSpace (FullTree spec) := hC.compact
  have : SecondCountableTopology (FullTree spec) := inferInstance
  -- Step 1: Extract a countable family of nonempty clopen sets refined inside every nonempty open set!
  obtain ⟨β, hβ_count, _, hβ_basis⟩ := TopologicalSpace.exists_countable_basis (FullTree spec)
  let βne := {u : Set (FullTree spec) // u ∈ β ∧ u.Nonempty}
  have hβne_count : Countable βne :=
    Set.countable_coe_iff.mpr (hβ_count.mono (show {u : Set (FullTree spec) | u ∈ β ∧ u.Nonempty} ⊆ β from fun _ h => h.1))
  have hβne_nonempty : Nonempty βne := by
    obtain ⟨x⟩ := hC.nonempty
    obtain ⟨u, huβ, hxu, _⟩ := hβ_basis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨u, huβ, x, hxu⟩⟩
  have hclop_in : ∀ u : βne, ∃ O : {S : Set (FullTree spec) // IsClopen S}, O.1.Nonempty ∧ O.1 ⊆ u.1 := fun u => by
    obtain ⟨x, hxu⟩ := u.2.2
    obtain ⟨O, hOcl, hxO, hOsub⟩ :=
      hC.clopenBasis.exists_subset_of_mem_open hxu (hβ_basis.isOpen u.2.1)
    exact ⟨⟨O, hOcl⟩, ⟨x, hxO⟩, hOsub⟩
  -- Enumerate all pairs `(u, w) : βne × Γ` by `ℕ`!
  have : Nonempty (βne × Γ) := ⟨(Classical.arbitrary βne, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (βne × Γ)
  let Oseq (n : ℕ) : {S : Set (FullTree spec) // IsClopen S} := Classical.choose (hclop_in (enum n).1)
  have hOseq_ne (n : ℕ) : (Oseq n).1.Nonempty := (Classical.choose_spec (hclop_in (enum n).1)).1
  have hOseq_sub (n : ℕ) : (Oseq n).1 ⊆ (enum n).1.1 := (Classical.choose_spec (hclop_in (enum n).1)).2
  let wseq (n : ℕ) : Γ := (enum n).2
  let bnd (U : {S : Set (FullTree spec) // IsClopen S}) : ℕ :=
    Classical.choose (exists_bitBound_of_isClopen U.2)
  have hbnd_ge1 (U : {S : Set (FullTree spec) // IsClopen S}) : 1 ≤ bnd U :=
    (Classical.choose_spec (exists_bitBound_of_isClopen U.2)).1
  have hbnd_dep (U : {S : Set (FullTree spec) // IsClopen S}) : DependsOnlyOnBitsBefore (bnd U) U.1 :=
    (Classical.choose_spec (exists_bitBound_of_isClopen U.2)).2
  -- Step 2: Strictly increasing free-bit indices `k : ℕ → ℕ` with `k n ≥ max (n + 1) (bnd (Oseq n))`!
  let k : ℕ → ℕ := Nat.rec (max 1 (bnd (Oseq 0))) (fun n prev => max (prev + 1) (bnd (Oseq (n + 1))))
  have hk_ge1 : ∀ n, 1 ≤ k n := by
    intro n; induction n with
    | zero => exact le_max_left _ _
    | succ n ih => exact (Nat.le_succ_of_le ih).trans (le_max_left _ _)
  have hk_bnd : ∀ n, bnd (Oseq n) ≤ k n := by
    intro n; cases n with
    | zero => exact le_max_right _ _
    | succ n => exact le_max_right _ _
  have hk_lt_succ : ∀ n, k n < k (n + 1) := fun n =>
    Nat.lt_of_succ_le (le_max_left _ _)
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ hk_lt_succ
  have hk_ge_succ : ∀ n, n + 1 ≤ k n := by
    intro n; induction n with
    | zero => exact hk_ge1 0
    | succ n ih => have := hk_lt_succ n; omega
  -- Step 3: For each `n`, pick `ρ n` with `ρ n (Oseq n) > 0`, form `η n` and `O' n`!
  let ρ (n : ℕ) : ClopenCharge (FullTree spec) ℚ :=
    Classical.choose (hpos (Oseq n).1 (Oseq n).2 (hOseq_ne n))
  have hρ_inv (n : ℕ) : ∀ c, (ρ n).Preserves (ρ n) (spec.fullTurn c) :=
    (Classical.choose_spec (hpos (Oseq n).1 (Oseq n).2 (hOseq_ne n))).1
  have hρ_pos (n : ℕ) : 0 < (ρ n).val (Oseq n) :=
    (Classical.choose_spec (hpos (Oseq n).1 (Oseq n).2 (hOseq_ne n))).2
  let η (n : ℕ) : ClopenCharge (FullTree spec) ℚ :=
    ((ρ n).pushforward (spec.forceBit (k n) true) (spec.continuous_forceBit (k n) true)).add
    (((ρ n).pushforward (spec.forceBit (k n) false) (spec.continuous_forceBit (k n) false)).neg)
  have hη_vanish : ∀ (n : ℕ) (U : {S : Set (FullTree spec) // IsClopen S}) (N : ℕ),
      N ≤ k n → DependsOnlyOnBitsBefore N U.1 → (η n).val U = 0 := by
    intro n U N hNk hdep
    have hpreT := forceBit_preimage_eq_of_depends (hk_ge1 n) hNk true hdep
    have hpreF := forceBit_preimage_eq_of_depends (hk_ge1 n) hNk false hdep
    change (ρ n).val ⟨spec.forceBit (k n) true ⁻¹' U.1, _⟩ +
      -((ρ n).val ⟨spec.forceBit (k n) false ⁻¹' U.1, _⟩) = 0
    rw [(ρ n).val_eq_of_eq _ U.2 hpreT, (ρ n).val_eq_of_eq _ U.2 hpreF, add_neg_cancel]
  have hη_inv : ∀ (n : ℕ) (c : spec.Col), (η n).Preserves (η n) (spec.fullTurn c) := by
    intro n c U
    have hinvol : ∀ z, spec.fullTurn c (spec.fullTurn c z) = z := spec.toColorGraph.invol c
    have hpre_comm : ∀ (V : {S : Set (FullTree spec) // IsClopen S}) (b : Bool),
        spec.forceBit (k n) b ⁻¹' (spec.fullTurn c '' V.1) =
        spec.fullTurn c '' (spec.forceBit (k n) b ⁻¹' V.1) := fun V b => by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hyV, hfy⟩
        refine ⟨spec.fullTurn c x, ?_, hinvol x⟩
        rw [spec.forceBit_comm_turn, ← hfy, hinvol y]; exact hyV
      · rintro ⟨y, hy, rfl⟩
        exact ⟨spec.forceBit (k n) b y, hy, (spec.forceBit_comm_turn (k n) b c y).symm⟩
    have hpf : ∀ b : Bool,
        ((ρ n).pushforward (spec.forceBit (k n) b) (spec.continuous_forceBit (k n) b)).Preserves
        ((ρ n).pushforward (spec.forceBit (k n) b) (spec.continuous_forceBit (k n) b))
        (spec.fullTurn c) := fun b V => by
      change (ρ n).val ⟨spec.forceBit (k n) b ⁻¹' (spec.fullTurn c '' V.1), _⟩ =
        (ρ n).val ⟨spec.forceBit (k n) b ⁻¹' V.1, _⟩
      let V' : {S : Set (FullTree spec) // IsClopen S} :=
        ⟨spec.forceBit (k n) b ⁻¹' V.1, V.2.preimage (spec.continuous_forceBit (k n) b)⟩
      have hcl : IsClopen (spec.fullTurn c '' V'.1) :=
        ⟨(spec.fullTurn c).isClosedMap _ V'.2.isClosed, (spec.fullTurn c).isOpenMap _ V'.2.isOpen⟩
      exact ((ρ n).val_eq_of_eq _ hcl (hpre_comm V b)).trans (hρ_inv n c V')
    change ((ρ n).pushforward _ _).val ⟨spec.fullTurn c '' U.1, _⟩ +
      -(((ρ n).pushforward _ _).val ⟨spec.fullTurn c '' U.1, _⟩) =
      ((ρ n).pushforward _ _).val U + -(((ρ n).pushforward _ _).val U)
    rw [hpf true U, hpf false U]
  -- Define `O' n = Oseq n ∩ {x | x.1.2.1 nil (k n) = true}`!
  have hbit_clop : ∀ m : ℕ, IsClopen {x : FullTree spec | x.1.2.1 RWord.nil m = true} := fun m => by
    have hc : Continuous (fun x : FullTree spec => x.1.2.1 RWord.nil m) :=
      (continuous_apply m).comp ((continuous_apply RWord.nil).comp
        ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal))
    exact ⟨isClosed_singleton.preimage hc, (isOpen_discrete ({true} : Set Bool)).preimage hc⟩
  let O' (n : ℕ) : {S : Set (FullTree spec) // IsClopen S} :=
    ⟨(Oseq n).1 ∩ {x : FullTree spec | x.1.2.1 RWord.nil (k n) = true},
      (Oseq n).2.inter (hbit_clop (k n))⟩
  have hO'_ne (n : ℕ) : (O' n).1.Nonempty := by
    obtain ⟨x, hxO⟩ := hOseq_ne n
    have hxT : spec.forceBit (k n) true x ∈ (Oseq n).1 := by
      have hpre := forceBit_preimage_eq_of_depends (hk_ge1 n) (hk_bnd n) true (hbnd_dep (Oseq n))
      exact Set.mem_preimage.mp (hpre.symm ▸ hxO)
    exact ⟨spec.forceBit (k n) true x, hxT, by simp [forceBit, x.2.1.1]⟩
  have hO'_ssub (n : ℕ) : (O' n).1 ⊂ (Oseq n).1 := by
    refine ⟨Set.inter_subset_left, fun hsub => ?_⟩
    obtain ⟨x, hxO⟩ := hOseq_ne n
    have hxF : spec.forceBit (k n) false x ∈ (Oseq n).1 := by
      have hpre := forceBit_preimage_eq_of_depends (hk_ge1 n) (hk_bnd n) false (hbnd_dep (Oseq n))
      exact Set.mem_preimage.mp (hpre.symm ▸ hxO)
    have hbit : (spec.forceBit (k n) false x).1.2.1 RWord.nil (k n) = true := (hsub hxF).2
    simp [forceBit, x.2.1.1] at hbit
  have hO'_dep (n : ℕ) : DependsOnlyOnBitsBefore (k n + 1) (O' n).1 := fun x y h1 h2 h3 => by
    have hO := (hbnd_dep (Oseq n)) x y h1 h2 (fun w m hm => h3 w m (by have := hk_bnd n; omega))
    have hb : x.1.2.1 RWord.nil (k n) = y.1.2.1 RWord.nil (k n) := h3 RWord.nil (k n) (Nat.lt_succ_self _)
    simp only [O', Set.mem_inter_iff, Set.mem_ofPred_eq, hO, hb]
  have hη_O' (n : ℕ) : (η n).val (O' n) = (ρ n).val (Oseq n) := by
    have hpreT : spec.forceBit (k n) true ⁻¹' (O' n).1 = (Oseq n).1 := by
      ext x
      have hpre := forceBit_preimage_eq_of_depends (hk_ge1 n) (hk_bnd n) true (hbnd_dep (Oseq n))
      have h1 : spec.forceBit (k n) true x ∈ (Oseq n).1 ↔ x ∈ (Oseq n).1 := Set.ext_iff.mp hpre x
      simp only [Set.mem_preimage, O', Set.mem_inter_iff, Set.mem_ofPred_eq, h1]
      simp [forceBit, x.2.1.1]
    have hpreF : spec.forceBit (k n) false ⁻¹' (O' n).1 = ∅ := by
      ext x; simp [O', forceBit]
    change (ρ n).val ⟨spec.forceBit (k n) true ⁻¹' (O' n).1, _⟩ +
      -((ρ n).val ⟨spec.forceBit (k n) false ⁻¹' (O' n).1, _⟩) = (ρ n).val (Oseq n)
    rw [(ρ n).val_eq_of_eq _ (Oseq n).2 hpreT, (ρ n).val_eq_of_eq _ isClopen_empty hpreF,
      (ρ n).empty, neg_zero, add_zero]
  -- Step 4: Recursively define `μseq : ℕ → ClopenCharge (FullTree spec) Γ`!
  let stepCharge (n : ℕ) (μ : ClopenCharge (FullTree spec) Γ) : ClopenCharge (FullTree spec) Γ :=
    let diff : Γ := wseq n - μ.val (O' n)
    let scale : ℚ := ((ρ n).val (Oseq n))⁻¹
    { val := fun U => μ.val U + (((η n).val U) * scale) • diff
      empty := by rw [μ.empty, (η n).empty, zero_mul, zero_smul, add_zero]
      add_disjoint := fun U V h => by
        rw [μ.add_disjoint U V h, (η n).add_disjoint U V h, add_mul, add_smul]
        abel }
  let μseq : ℕ → ClopenCharge (FullTree spec) Γ := Nat.rec μ₀ stepCharge
  have hμseq_inv : ∀ (n : ℕ) (c : spec.Col), (μseq n).Preserves (μseq n) (spec.fullTurn c) := by
    intro n; induction n with
    | zero => exact hμ₀_inv
    | succ n ih =>
      intro c U
      change (μseq n).val ⟨spec.fullTurn c '' U.1, _⟩ +
        (((η n).val ⟨spec.fullTurn c '' U.1, _⟩) * _) • _ =
        (μseq n).val U + (((η n).val U) * _) • _
      rw [ih c U, hη_inv n c U]
  -- Stabilization: if `DependsOnlyOnBitsBefore N U.1`, then `μseq m U = μseq M U` for all `m ≥ M`
  -- whenever `N ≤ k M` (in particular for `M = N`, since `N < N + 1 ≤ k N`)!
  have hstab : ∀ (U : {S : Set (FullTree spec) // IsClopen S}) (N M : ℕ),
      DependsOnlyOnBitsBefore N U.1 → N ≤ k M → ∀ m, M ≤ m → (μseq m).val U = (μseq M).val U := by
    intro U N M hdep hNM m hmM
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmM
    clear hmM
    induction t with
    | zero => simp
    | succ t ih =>
      have hle : N ≤ k (M + t) := hNM.trans (hk_mono.monotone (Nat.le_add_right M t))
      have h0 : (η (M + t)).val U = 0 := hη_vanish (M + t) U N hle hdep
      change (μseq (M + t)).val U + (((η (M + t)).val U) * _) • _ = (μseq M).val U
      rw [h0, zero_mul, zero_smul, add_zero, ih]
  have hμseq_at_succ : ∀ n, (μseq (n + 1)).val (O' n) = wseq n := fun n => by
    change (μseq n).val (O' n) + (((η n).val (O' n)) * ((ρ n).val (Oseq n))⁻¹) • (wseq n - (μseq n).val (O' n)) = wseq n
    rw [hη_O' n, mul_inv_cancel₀ (hρ_pos n).ne', one_smul, add_sub_cancel]
  -- Step 5: Define the stabilized limit `μ` at `bnd U`!
  let μ : ClopenCharge (FullTree spec) Γ :=
    { val := fun U => (μseq (bnd U)).val U
      empty := by
        have h := hstab ⟨∅, isClopen_empty⟩ 1 0 (fun _ _ _ _ _ => Iff.rfl) (hk_ge1 0) (bnd ⟨∅, isClopen_empty⟩) (Nat.zero_le _)
        rw [h]; exact μ₀.empty
      add_disjoint := fun U V hdisj => by
        let M := max (bnd ⟨U.1 ∪ V.1, U.2.union V.2⟩) (max (bnd U) (bnd V))
        have hM_UV : bnd ⟨U.1 ∪ V.1, U.2.union V.2⟩ ≤ M := le_max_left _ _
        have hM_U : bnd U ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have hM_V : bnd V ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        have h1 := hstab ⟨U.1 ∪ V.1, U.2.union V.2⟩ (bnd ⟨U.1 ∪ V.1, U.2.union V.2⟩)
          (bnd ⟨U.1 ∪ V.1, U.2.union V.2⟩) (hbnd_dep _) (by have := hk_ge_succ (bnd ⟨U.1 ∪ V.1, U.2.union V.2⟩); omega) M hM_UV
        have h2 := hstab U (bnd U) (bnd U) (hbnd_dep U) (by have := hk_ge_succ (bnd U); omega) M hM_U
        have h3 := hstab V (bnd V) (bnd V) (hbnd_dep V) (by have := hk_ge_succ (bnd V); omega) M hM_V
        rw [← h1, ← h2, ← h3]
        exact (μseq M).add_disjoint U V hdisj }
  refine ⟨μ, ?_, ?_, ?_⟩
  · -- Filling!
    intro U hUne w
    obtain ⟨x, hxU⟩ := hUne
    obtain ⟨u, huβ, hxu, huU⟩ := hβ_basis.exists_subset_of_mem_open hxU U.2.isOpen
    obtain ⟨n, hn⟩ := henum (⟨u, huβ, x, hxu⟩, w)
    have hOn_sub : (Oseq n).1 ⊆ U.1 := (hOseq_sub n).trans (by rw [congrArg Prod.fst hn]; exact huU)
    have hwn : wseq n = w := congrArg Prod.snd hn
    refine ⟨O' n, hO'_ne n, (hO'_ssub n).trans_subset hOn_sub, ?_⟩
    -- Evaluate `μ (O' n)` at `M = max (n + 1) (bnd (O' n))`!
    let M := max (n + 1) (bnd (O' n))
    have h1 := hstab (O' n) (bnd (O' n)) (bnd (O' n)) (hbnd_dep (O' n))
      (by have := hk_ge_succ (bnd (O' n)); omega) M (le_max_right _ _)
    have h2 := hstab (O' n) (k n + 1) (n + 1) (hO'_dep n)
      (Nat.succ_le_of_lt (hk_lt_succ n)) M (le_max_left _ _)
    change (μseq (bnd (O' n))).val (O' n) = w
    rw [← h1, h2, hμseq_at_succ n, hwn]
  · -- Old-edge invariance!
    intro c U
    let U' : {S : Set (FullTree spec) // IsClopen S} :=
      ⟨spec.fullTurn c '' U.1, ⟨(spec.fullTurn c).isClosedMap _ U.2.isClosed,
        (spec.fullTurn c).isOpenMap _ U.2.isOpen⟩⟩
    let M := max (bnd U') (bnd U)
    have h1 := hstab U' (bnd U') (bnd U') (hbnd_dep U') (by have := hk_ge_succ (bnd U'); omega) M (le_max_left _ _)
    have h2 := hstab U (bnd U) (bnd U) (hbnd_dep U) (by have := hk_ge_succ (bnd U); omega) M (le_max_right _ _)
    change (μseq (bnd U')).val U' = (μseq (bnd U)).val U
    rw [← h1, ← h2]
    exact hμseq_inv M c U
  · -- Agreement with `μ₀` on every `DependsOnlyOnBitsBefore 1` clopen set!
    intro U hdep1
    exact hstab U 1 0 hdep1 (hk_ge1 0) (bnd U) (Nat.zero_le _)

/-- **Bundled §6 output**: Filling, old-edge-invariant `ChargeVec g`-valued charges on all four
partial spaces `(T₀, T₁, U₀, U₁)` (with separate `(aT0, aT1)` for `T` and `(aU0, aU1)` for `U`)
with all exact terminal-cell and side-difference totals! -/
theorem exists_filling_partial_charges {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (aT0 aT1 aU0 aU1 g : Fin d → ℕ) :
    ∃ (μT0 : ClopenCharge (FullTree (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec) (ChargeVec g))
      (μT1 : ClopenCharge (FullTree (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec) (ChargeVec g))
      (μU0 : ClopenCharge (FullTree (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec) (ChargeVec g))
      (μU1 : ClopenCharge (FullTree (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec) (ChargeVec g)),
      μT0.Filling ∧ μT1.Filling ∧ μU0.Filling ∧ μU1.Filling ∧
      (∀ c, μT0.Preserves μT0 ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.fullTurn c)) ∧
      (∀ c, μT1.Preserves μT1 ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.fullTurn c)) ∧
      (∀ c, μU0.Preserves μU0 ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.fullTurn c)) ∧
      (∀ c, μU1.Preserves μU1 ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.fullTurn c)) ∧
      (∀ c z, μT0.val ⟨termCellT hd hm aT0 aT1 g false c z, isClopen_termCellT hd hm aT0 aT1 g false c z⟩ =
        if c = cStar d then bVec z else 0) ∧
      (∀ c z, μT1.val ⟨termCellT hd hm aT0 aT1 g true c z, isClopen_termCellT hd hm aT0 aT1 g true c z⟩ = 0) ∧
      (∀ c z, μU0.val ⟨termCellU hd hm aU0 aU1 g false c z, isClopen_termCellU hd hm aU0 aU1 g false c z⟩ = 0) ∧
      (∀ c z, μU1.val ⟨termCellU hd hm aU0 aU1 g true c z, isClopen_termCellU hd hm aU0 aU1 g true c z⟩ = 0) ∧
      (μT0.val ⟨sideSet _ false, isClopen_sideSet _ false⟩ -
        μT0.val ⟨sideSet _ true, isClopen_sideSet _ true⟩ = oneVec) ∧
      (∀ s, μT1.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ = 0) ∧
      (∀ s, μU0.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ = 0) ∧
      (∀ s, μU1.val ⟨sideSet _ s, isClopen_sideSet _ s⟩ = 0) := by
  obtain ⟨ρT0, _, hinvT0, hposT0⟩ :=
    exists_pos_invariant_charge_T (a0 := aT0) (a1 := aT1) (g := g) hd hm false
  obtain ⟨μT0, hFT0, hIT0, hEqT0⟩ := upgrade_filling_charge
    (initChargeT0 hd hm aT0 aT1 g) (initChargeT0_invariant hd hm aT0 aT1 g)
    (fun O hO hOne => ⟨ρT0, hinvT0, hposT0 O hO hOne⟩)
  obtain ⟨ρT1, _, hinvT1, hposT1⟩ :=
    exists_pos_invariant_charge_T (a0 := aT0) (a1 := aT1) (g := g) hd hm true
  obtain ⟨μT1, hFT1, hIT1, hEqT1⟩ := upgrade_filling_charge
    (ClopenCharge.zero (X := FullTree (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec) (Γ := ChargeVec g))
    (fun _ _ => rfl)
    (fun O hO hOne => ⟨ρT1, hinvT1, hposT1 O hO hOne⟩)
  obtain ⟨μU0, hFU0, hIU0, hEqU0⟩ := upgrade_filling_charge
    (ClopenCharge.zero (X := FullTree (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec) (Γ := ChargeVec g))
    (fun _ _ => rfl)
    (fun O hO hOne => by
      obtain ⟨ρ, _, hinv, hpos⟩ := exists_pos_invariant_charge_U hd hm false hO hOne
      exact ⟨ρ, hinv, hpos⟩)
  obtain ⟨μU1, hFU1, hIU1, hEqU1⟩ := upgrade_filling_charge
    (ClopenCharge.zero (X := FullTree (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec) (Γ := ChargeVec g))
    (fun _ _ => rfl)
    (fun O hO hOne => by
      obtain ⟨ρ, _, hinv, hpos⟩ := exists_pos_invariant_charge_U hd hm true hO hOne
      exact ⟨ρ, hinv, hpos⟩)
  refine ⟨μT0, μT1, μU0, μU1, hFT0, hFT1, hFU0, hFU1, hIT0, hIT1, hIU0, hIU1,
    fun c z => (hEqT0 _ (dependsOnlyOnBitsBefore_of_bare (fun r : BareRaw (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec =>
      (r RWord.nil).2.1.1 = 2 * m ∧
      termColor d hd ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt r RWord.nil) = c ∧
      termDeficit ((partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.bareStarAt r RWord.nil) = z))).trans
      (initChargeT0_termCell hd hm aT0 aT1 g c z),
    fun c z => hEqT1 _ (dependsOnlyOnBitsBefore_of_bare (fun r : BareRaw (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec =>
      (r RWord.nil).2.1.1 = 2 * m ∧
      termColor d hd ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt r RWord.nil) = c ∧
      termDeficit ((partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.bareStarAt r RWord.nil) = z)),
    fun c z => hEqU0 _ (dependsOnlyOnBitsBefore_of_bare (fun r : BareRaw (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec =>
      (r RWord.nil).2.1.1 = 2 * m ∧
      termColor d hd ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
        ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt r RWord.nil)) = c ∧
      termDeficit ((partialBlockSpec d hd m hm aU0 aU1 g false).projStar
        ((partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.bareStarAt r RWord.nil)) = z)),
    fun c z => hEqU1 _ (dependsOnlyOnBitsBefore_of_bare (fun r : BareRaw (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec =>
      (r RWord.nil).2.1.1 = 2 * m ∧
      termColor d hd ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
        ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt r RWord.nil)) = c ∧
      termDeficit ((partialBlockSpec d hd m hm aU0 aU1 g true).projStar
        ((partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.bareStarAt r RWord.nil)) = z)), ?_,
    fun s => hEqT1 _ (dependsOnlyOnBitsBefore_of_bare (fun r =>
      (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.side (r RWord.nil).2.1 = s)),
    fun s => hEqU0 _ (dependsOnlyOnBitsBefore_of_bare (fun r =>
      (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.side (r RWord.nil).2.1 = s)),
    fun s => hEqU1 _ (dependsOnlyOnBitsBefore_of_bare (fun r =>
      (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.side (r RWord.nil).2.1 = s))⟩
  rw [hEqT0 _ (dependsOnlyOnBitsBefore_of_bare (fun r =>
        (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.side (r RWord.nil).2.1 = false)),
      hEqT0 _ (dependsOnlyOnBitsBefore_of_bare (fun r =>
        (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.side (r RWord.nil).2.1 = true))]
  exact initChargeT0_side_diff hd hm aT0 aT1 g

end Charges
end Paper3
