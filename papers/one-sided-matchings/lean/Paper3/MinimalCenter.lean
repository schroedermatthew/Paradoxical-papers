import Mathlib.Data.Finsupp.Encodable
import Paper3.RealIndependence
import Paper3.StoneSpace

/-!
# Paper 3, Appendix B.2: Minimal homeomorphism on a Cantor space preserving a filling charge

Proves `exists_minimal_center_space`: for any countable `ℚ`-vector space `Γ` and prescribed
`total : Γ`, constructs a Cantor space `P` with a filling clopen charge `μ : ClopenCharge P Γ`
of total `total` and an aperiodic minimal charge-preserving homeomorphism `L : P ≃ₜ P`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace MinimalCenter

/-! #### Step 5: Main Appendix B.2 Theorem (`exists_minimal_center_space`) -/

/-- **Appendix B.2**: For any countable `ℚ`-vector space `Γ` and any prescribed total `total : Γ`,
there exists a Cantor space `P`, a filling clopen charge `μ : ClopenCharge P Γ` of total `total`,
and a minimal charge-preserving homeomorphism `L : P ≃ₜ P` with no periodic points. -/
theorem exists_minimal_center_space (Γ : Type*) [AddCommGroup Γ] [Module ℚ Γ] [Countable Γ]
    (total : Γ) :
    ∃ (P : Type) (_ : TopologicalSpace P) (μ : ClopenCharge P Γ) (L : P ≃ₜ P),
      IsCantor P ∧
      μ.Filling ∧
      μ.total = total ∧
      μ.Preserves μ L ∧
      (∀ (x : P) (U : Set P), IsOpen U → U.Nonempty → ∃ n : ℕ, L^[n] x ∈ U ∨ L.symm^[n] x ∈ U) ∧
      (∀ (x : P) (n : ℕ), 0 < n → L^[n] x ≠ x) := by
  -- 1. Embed `Fin 3 ⊕ Γ` into `ℕ` sending `Sum.inl 0 ↦ 0` so `gen (Sum.inl 0) = 1`.
  obtain ⟨e0, he0⟩ := Countable.exists_injective_nat (Fin 3 ⊕ Γ)
  let e : Fin 3 ⊕ Γ → ℕ := fun i => if i = Sum.inl 0 then 0 else e0 i + 1
  have he_inj : Function.Injective e := by
    intro i j hij
    by_cases hi : i = Sum.inl 0 <;> by_cases hj : j = Sum.inl 0 <;>
      simp only [e, hi, hj, ↓reduceIte] at hij
    · exact hi.trans hj.symm
    · omega
    · omega
    · exact he0 (by omega)
  let gen : Fin 3 ⊕ Γ → ℝ := fun i => qIndepSeq (e i)
  have hgen_ind : LinearIndependent ℚ gen := linearIndependent_qIndepSeq.comp e he_inj
  have hgen0 : gen (Sum.inl 0) = 1 := by simp [gen, e, qIndepSeq_zero]
  let α : ℝ := gen (Sum.inl 1)
  let β : ℝ := gen (Sum.inl 2)
  let φ : (Fin 3 ⊕ Γ →₀ ℤ) →+ ℝ := (Finsupp.linearCombination ℤ gen).toAddMonoidHom
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hEq
    have hsub : φ (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
    let cQ : Fin 3 ⊕ Γ →₀ ℚ := c₁.mapRange (Int.cast : ℤ → ℚ) (by simp) -
      c₂.mapRange (Int.cast : ℤ → ℚ) (by simp)
    have hQ0 : Finsupp.linearCombination ℚ gen cQ = 0 := by
      have hmap (c : Fin 3 ⊕ Γ →₀ ℤ) :
          Finsupp.linearCombination ℚ gen (c.mapRange (Int.cast : ℤ → ℚ) (by simp)) = φ c := by
        change (c.mapRange (Int.cast : ℤ → ℚ) (by simp)).sum (fun i r => r • gen i) =
          c.sum (fun i n => n • gen i)
        rw [Finsupp.sum_mapRange_index (by simp)]
        refine Finsupp.sum_congr fun i _ => ?_
        simp [zsmul_eq_mul, Rat.smul_def]
      rw [map_sub, hmap c₁, hmap c₂, ← map_sub, hsub]
    have hcQ0 : cQ = 0 := linearIndependent_iff.mp hgen_ind cQ hQ0
    ext i
    have hi := congrArg (fun f : Fin 3 ⊕ Γ →₀ ℚ => f i) hcQ0
    dsimp [cQ] at hi
    rw [FunLike.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
        FunLike.coe_zero, Pi.zero_apply] at hi
    exact_mod_cast sub_eq_zero.mp hi
  let H : AddSubgroup ℝ := φ.range
  let zsmulHom (w : Γ) : ℤ →+ Γ :=
    { toFun := fun n => n • w
      map_zero' := zero_zsmul w
      map_add' := fun a b => add_zsmul w a b }
  let ψ : (Fin 3 ⊕ Γ →₀ ℤ) →+ Γ :=
    Finsupp.liftAddHom fun i =>
      match i with
      | Sum.inl 0 => zsmulHom total
      | Sum.inl 1 => 0
      | Sum.inl 2 => 0
      | Sum.inr w => zsmulHom w
  let π : H →+ Γ :=
    { toFun := fun x => ψ (Classical.choose x.2)
      map_zero' := by
        have h0 : Classical.choose (H.zero_mem) = 0 :=
          hφ_inj ((Classical.choose_spec H.zero_mem).trans (map_zero φ).symm)
        rw [h0, map_zero]
      map_add' := fun x y => by
        have hxy : Classical.choose (H.add_mem x.2 y.2) =
            Classical.choose x.2 + Classical.choose y.2 := by
          apply hφ_inj
          rw [Classical.choose_spec (H.add_mem x.2 y.2), map_add,
              Classical.choose_spec x.2, Classical.choose_spec y.2]
        rw [hxy, map_add] }
  have hπ_φ : ∀ c : Fin 3 ⊕ Γ →₀ ℤ, π ⟨φ c, ⟨c, rfl⟩⟩ = ψ c := fun c => by
    have hch : Classical.choose (⟨c, rfl⟩ : φ c ∈ H) = c :=
      hφ_inj (Classical.choose_spec (⟨c, rfl⟩ : φ c ∈ H))
    exact congrArg ψ hch
  have h1H : (1 : ℝ) ∈ H := ⟨Finsupp.single (Sum.inl 0) 1, by simp [φ, hgen0]⟩
  have hαH : α ∈ H := ⟨Finsupp.single (Sum.inl 1) 1, by simp [φ, α]⟩
  have hβH : β ∈ H := ⟨Finsupp.single (Sum.inl 2) 1, by simp [φ, β]⟩
  have htH : ∀ w : Γ, gen (Sum.inr w) ∈ H := fun w =>
    ⟨Finsupp.single (Sum.inr w) 1, by simp [φ]⟩
  have hπ1 : π ⟨1, h1H⟩ = total := by
    have h := hπ_φ (Finsupp.single (Sum.inl 0) 1)
    have hEq : (⟨φ (Finsupp.single (Sum.inl 0) 1), ⟨Finsupp.single (Sum.inl 0) 1, rfl⟩⟩ : H) = ⟨1, h1H⟩ := by
      ext; simp [φ, hgen0]
    rw [hEq] at h; simpa [ψ, zsmulHom] using h
  have hπα : π ⟨α, hαH⟩ = 0 := by
    have h := hπ_φ (Finsupp.single (Sum.inl 1) 1)
    have hEq : (⟨φ (Finsupp.single (Sum.inl 1) 1), ⟨Finsupp.single (Sum.inl 1) 1, rfl⟩⟩ : H) = ⟨α, hαH⟩ := by
      ext; simp [φ, α]
    rw [hEq] at h; simpa [ψ] using h
  have hπβ : π ⟨β, hβH⟩ = 0 := by
    have h := hπ_φ (Finsupp.single (Sum.inl 2) 1)
    have hEq : (⟨φ (Finsupp.single (Sum.inl 2) 1), ⟨Finsupp.single (Sum.inl 2) 1, rfl⟩⟩ : H) = ⟨β, hβH⟩ := by
      ext; simp [φ, β]
    rw [hEq] at h; simpa [ψ] using h
  have hπt : ∀ w : Γ, π ⟨gen (Sum.inr w), htH w⟩ = w := fun w => by
    have h := hπ_φ (Finsupp.single (Sum.inr w) 1)
    have hEq : (⟨φ (Finsupp.single (Sum.inr w) 1), ⟨Finsupp.single (Sum.inr w) 1, rfl⟩⟩ : H) =
        ⟨gen (Sum.inr w), htH w⟩ := by ext; simp [φ]
    rw [hEq] at h; simpa [ψ, zsmulHom] using h
  have : Countable H :=
    Function.Injective.countable (f := fun x : H => Classical.choose x.2) fun x y h => by
      have hx := Classical.choose_spec x.2
      have hy := Classical.choose_spec y.2
      dsimp only at h
      rw [h] at hx
      exact Subtype.ext (hx.symm.trans hy)
  have hind_pair : ∀ i₁ i₂ : Fin 3 ⊕ Γ, i₁ ≠ i₂ →
      ∀ (p q : ℤ), (p : ℝ) * gen i₁ + (q : ℝ) * gen i₂ = 0 → p = 0 ∧ q = 0 := by
    intro i₁ i₂ hne p q h0
    have hc : φ (Finsupp.single i₁ p + Finsupp.single i₂ q) = 0 := by
      simp [φ, zsmul_eq_mul, h0]
    have hzero : Finsupp.single i₁ p + Finsupp.single i₂ q = 0 := hφ_inj (hc.trans (map_zero φ).symm)
    have h1' := congrArg (fun f : Fin 3 ⊕ Γ →₀ ℤ => f i₁) hzero
    have h2' := congrArg (fun f : Fin 3 ⊕ Γ →₀ ℤ => f i₂) hzero
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm] at h1' h2'
    exact ⟨h1', h2'⟩
  have hfiber_dense : ∀ (w : Γ) (a b : ℝ), a < b → ∃ x : H, a < (x : ℝ) ∧ (x : ℝ) < b ∧ π x = w := by
    intro w a b hab
    let mid : ℝ := (a + b) / 2
    let ε : ℝ := (b - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨p, q, hdist⟩ := dense_int_combo (hind_pair (Sum.inl 1) (Sum.inl 2) (by simp))
      (mid - gen (Sum.inr w)) ε hε
    let x : H := ⟨gen (Sum.inr w), htH w⟩ + p • ⟨α, hαH⟩ + q • ⟨β, hβH⟩
    refine ⟨x, ?_, ?_, ?_⟩
    · have hval : (x : ℝ) = gen (Sum.inr w) + ((p : ℝ) * α + (q : ℝ) * β) := by
        simp [x, zsmul_eq_mul]; ring
      rw [hval]; rw [abs_lt] at hdist; dsimp [mid, ε] at hdist; linarith
    · have hval : (x : ℝ) = gen (Sum.inr w) + ((p : ℝ) * α + (q : ℝ) * β) := by
        simp [x, zsmul_eq_mul]; ring
      rw [hval]; rw [abs_lt] at hdist; dsimp [mid, ε] at hdist; linarith
    · simp [x, map_add, map_zsmul, hπt, hπα, hπβ]
  -- 2. Instantiate Stone space `P`, Cantor property, and filling charge `μ` of total `total`.
  let P := StoneSpace h1H
  have hH_count : Countable H := by
    have hsurj : Function.Surjective (fun f : (Fin 3 ⊕ Γ) →₀ ℤ => (⟨φ f, ⟨f, rfl⟩⟩ : H)) := by
      rintro ⟨_, f, rfl⟩
      exact ⟨f, rfl⟩
    exact hsurj.countable
  have hP_cantor : IsCantor P := isCantor_stoneSpace h1H fun a b hab =>
    let ⟨c, h1, h2, _⟩ := hfiber_dense 0 a b hab; ⟨c, h1, h2⟩
  let μ : ClopenCharge P Γ := stoneCharge h1H π
  have hμ_total : μ.total = total := (stoneCharge_total h1H π).trans hπ1
  have hμ_filling : μ.Filling := stoneCharge_filling h1H π hfiber_dense
  -- 3. Minimal charge-preserving homeomorphism `L : P ≃ₜ P` induced by `rot α`.
  let L : P ≃ₜ P :=
    { toFun := rotHomeo h1H α hαH
      invFun := rotHomeo h1H (-α) (H.neg_mem hαH)
      left_inv := fun p => Subtype.ext (funext fun U => by
        change p.1 (rotPre h1H α hαH (rotPre h1H (-α) (H.neg_mem hαH) U)) = p.1 U
        rw [rotPre_comp h1H (-α) α (H.neg_mem hαH) hαH U]
        have h0 : rotPre h1H (-α + α) (H.add_mem (H.neg_mem hαH) hαH) U = rotPre h1H 0 H.zero_mem U :=
          Subtype.ext (by simp [rotPre])
        rw [h0, rotPre_zero h1H])
      right_inv := fun p => Subtype.ext (funext fun U => by
        change p.1 (rotPre h1H (-α) (H.neg_mem hαH) (rotPre h1H α hαH U)) = p.1 U
        rw [rotPre_comp h1H α (-α) hαH (H.neg_mem hαH) U]
        have h0 : rotPre h1H (α + -α) (H.add_mem hαH (H.neg_mem hαH)) U = rotPre h1H 0 H.zero_mem U :=
          Subtype.ext (by simp [rotPre])
        rw [h0, rotPre_zero h1H])
      continuous_toFun := continuous_rotHomeo h1H α hαH
      continuous_invFun := continuous_rotHomeo h1H (-α) (H.neg_mem hαH) }
  have hL_iter : ∀ (n : ℕ) (p : P), L^[n] p = rotHomeo h1H ((n : ℝ) * α)
      (by simpa [nsmul_eq_mul] using H.nsmul_mem hαH n) p := by
    intro n
    induction n with
    | zero =>
      intro p; apply Subtype.ext; funext U
      have hmem0 : ((0 : ℕ) : ℝ) * α ∈ H := by simp
      change p.1 U = p.1 (rotPre h1H (((0 : ℕ) : ℝ) * α) hmem0 U)
      have h0 : rotPre h1H (((0 : ℕ) : ℝ) * α) hmem0 U = rotPre h1H 0 H.zero_mem U :=
        Subtype.ext (by simp [rotPre])
      rw [h0, rotPre_zero h1H]
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', ih p]
      apply Subtype.ext; funext U
      have hmem_n : (n : ℝ) * α ∈ H := by simpa [nsmul_eq_mul] using H.nsmul_mem hαH n
      have hmem_n1 : ((n + 1 : ℕ) : ℝ) * α ∈ H := by simpa [nsmul_eq_mul] using H.nsmul_mem hαH (n + 1)
      change p.1 (rotPre h1H ((n : ℝ) * α) hmem_n (rotPre h1H α hαH U)) =
        p.1 (rotPre h1H (((n + 1 : ℕ) : ℝ) * α) hmem_n1 U)
      rw [rotPre_comp h1H α ((n : ℝ) * α) hαH hmem_n U]
      exact congrArg p.1 (Subtype.ext (by simp [rotPre, add_mul, add_comm]))
  have hL_symm_iter : ∀ (n : ℕ) (p : P), L.symm^[n] p = rotHomeo h1H ((-(n : ℤ) : ℝ) * α)
      (by simpa [zsmul_eq_mul] using H.zsmul_mem hαH (-n)) p := by
    intro n
    induction n with
    | zero =>
      intro p; apply Subtype.ext; funext U
      have hmem0 : (-(0 : ℤ) : ℝ) * α ∈ H := by simp
      change p.1 U = p.1 (rotPre h1H ((-(0 : ℤ) : ℝ) * α) hmem0 U)
      have h0 : rotPre h1H ((-(0 : ℤ) : ℝ) * α) hmem0 U = rotPre h1H 0 H.zero_mem U :=
        Subtype.ext (by simp [rotPre])
      rw [h0, rotPre_zero h1H]
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', ih p]
      apply Subtype.ext; funext U
      have hmem_n : (-(n : ℤ) : ℝ) * α ∈ H := by simpa [zsmul_eq_mul] using H.zsmul_mem hαH (-n)
      have hmem_n1 : (-((n + 1 : ℕ) : ℤ) : ℝ) * α ∈ H := by simpa [zsmul_eq_mul] using H.zsmul_mem hαH (-(n + 1 : ℕ))
      change p.1 (rotPre h1H ((-(n : ℤ) : ℝ) * α) hmem_n (rotPre h1H (-α) (H.neg_mem hαH) U)) =
        p.1 (rotPre h1H ((-((n + 1 : ℕ) : ℤ) : ℝ) * α) hmem_n1 U)
      rw [rotPre_comp h1H (-α) ((-(n : ℤ) : ℝ) * α) (H.neg_mem hαH) hmem_n U]
      have harg : -α + (-(n : ℤ) : ℝ) * α = (-((n + 1 : ℕ) : ℤ) : ℝ) * α := by push_cast; ring
      exact congrArg p.1 (Subtype.ext (by dsimp only [rotPre]; rw [harg]))
  have hL_pres : μ.Preserves μ L := by
    intro E
    let U := Classical.choose (clopen_eq_hat h1H E.1 E.2)
    have hUE : hat h1H U = E.1 := (Classical.choose_spec (clopen_eq_hat h1H E.1 E.2)).1
    have himg : L '' E.1 = hat h1H (rotPre h1H (-α) (H.neg_mem hαH) U) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [← hUE] at hp
        change p.1 (rotPre h1H α hαH (rotPre h1H (-α) (H.neg_mem hαH) U)) = true
        rw [rotPre_comp h1H (-α) α (H.neg_mem hαH) hαH U]
        have h0 : rotPre h1H (-α + α) (H.add_mem (H.neg_mem hαH) hαH) U = rotPre h1H 0 H.zero_mem U :=
          Subtype.ext (by simp [rotPre])
        rw [h0, rotPre_zero h1H]; exact hp
      · intro hq
        refine ⟨L.symm q, ?_, L.apply_symm_apply q⟩
        rw [← hUE]; exact hq
    rw [μ.val_eq_of_eq ⟨L.isClosedMap _ E.2.isClosed, L.isOpenMap _ E.2.isOpen⟩ (isClopen_hat h1H _) himg,
        stoneCharge_hat h1H π, μ.val_eq_of_eq E.2 (isClopen_hat h1H U) hUE.symm, stoneCharge_hat h1H π]
    exact rotPre_charge h1H π (-α) (H.neg_mem hαH) U
  -- 4. Minimality of `L` via constructive shift cover (`exists_rot_cover_Ico`).
  have hind_α1 : ∀ p q : ℤ, (p : ℝ) * α + (q : ℝ) = 0 → p = 0 ∧ q = 0 := fun p q h =>
    hind_pair (Sum.inl 1) (Sum.inl 0) (by simp) p q (by rw [hgen0, mul_one]; exact h)
  have hL_min : ∀ (x : P) (E : Set P), IsOpen E → E.Nonempty →
      ∃ n : ℕ, L^[n] x ∈ E ∨ L.symm^[n] x ∈ E := by
    intro x E hEopen ⟨y, hyE⟩
    obtain ⟨U, hyU, hUE⟩ := hat_base h1H E hEopen y hyE
    have hUne : U.1.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hUbot : U = botA H := Subtype.ext hemp
      rw [hUbot] at hyU; simp [hat, y.2.1] at hyU
    obtain ⟨P0, hP0⟩ := (isIntAlg_iff_exists_partition h1H U.1).mp U.2
    obtain ⟨x₀, hx₀U⟩ := hUne
    obtain ⟨j, hj, _⟩ := P0.existsUnique_seg (hP0.1 hx₀U)
    have hseg_sub : P0.seg j ⊆ U.1 :=
      (hP0.2 j).resolve_right fun hdisj => Set.disjoint_left.mp hdisj hj hx₀U
    have hlt := P0.seg_left_lt_right j
    let a := P0.pts[j.1]'(by have := j.2; omega)
    let b := P0.pts[j.1 + 1]'(by have := j.2; omega)
    have ha0 : 0 ≤ a := (P0.mem_Icc_of_mem (List.getElem_mem _)).1
    have hb1 : b ≤ 1 := (P0.mem_Icc_of_mem (List.getElem_mem _)).2
    obtain ⟨k, M, hcov_ab⟩ := exists_rot_cover_Ico ha0 hlt hb1 hind_α1
    let fU (m : Fin (M + 1)) : IntAlg H :=
      rotPre h1H (((m.1 : ℤ) * k : ℤ) * α) (by simpa [zsmul_eq_mul] using H.zsmul_mem hαH ((m.1 : ℤ) * k)) U
    have hun_eq : ∀ (T : Finset (Fin (M + 1))),
        ∃ W : IntAlg H, W.1 = (⋃ m ∈ T, (fU m).1) ∧ (x.1 W = true ↔ ∃ m ∈ T, x.1 (fU m) = true) := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨botA H, by simp [botA], by simp [x.2.1]⟩
      | insert a' T _ ih =>
        obtain ⟨W, hW1, hWx⟩ := ih
        refine ⟨unionA (fU a') W, by ext t; simp [unionA, hW1], ?_⟩
        rw [x.2.2.2.1, Bool.or_eq_true, hWx]; simp
    obtain ⟨W, hW1, hWx⟩ := hun_eq Finset.univ
    have hWtop : W = topA h1H := Subtype.ext (by
      ext t; rw [hW1]; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, topA]
      exact ⟨fun ⟨m, hm⟩ => hm.1, fun ht => by
        obtain ⟨m, hm⟩ := hcov_ab t ht
        exact ⟨m, ht, hseg_sub hm⟩⟩)
    rw [hWtop, x.2.2.1] at hWx
    obtain ⟨m, _, hm⟩ := hWx.mp rfl
    rcases Int.eq_nat_or_neg ((m.1 : ℤ) * k) with ⟨r, hr | hr⟩
    · refine ⟨r, Or.inl (hUE ?_)⟩
      rw [hL_iter r x]
      have hmem_r : (r : ℝ) * α ∈ H := by simpa [nsmul_eq_mul] using H.nsmul_mem hαH r
      have hEq : rotPre h1H ((r : ℝ) * α) hmem_r U = fU m :=
        Subtype.ext (by simp only [rotPre, fU, hr, Int.cast_natCast])
      change x.1 (rotPre h1H ((r : ℝ) * α) hmem_r U) = true
      rw [hEq]; exact hm
    · refine ⟨r, Or.inr (hUE ?_)⟩
      rw [hL_symm_iter r x]
      have hmem_r : (-(r : ℤ) : ℝ) * α ∈ H := by simpa [zsmul_eq_mul] using H.zsmul_mem hαH (-r)
      have hEq : rotPre h1H ((-(r : ℤ) : ℝ) * α) hmem_r U = fU m :=
        Subtype.ext (by
          dsimp only [rotPre, fU]
          have hr' : (((m.1 : ℤ) * k : ℤ) : ℝ) = (-(r : ℤ) : ℝ) := by exact_mod_cast hr
          rw [hr'])
      change x.1 (rotPre h1H ((-(r : ℤ) : ℝ) * α) hmem_r U) = true
      rw [hEq]; exact hm
  -- 5. Aperiodicity from minimality + Cantor (Appendix B.2): a periodic orbit is finite,
  -- hence closed, and cannot cover the infinite Cantor space `P`, contradicting minimality!
  have hL_aper : ∀ (x : P) (n : ℕ), 0 < n → L^[n] x ≠ x := by
    intro x n hn heq
    have := hP_cantor.metrizable
    let orb : Finset P := (Finset.range n).image (fun k => L^[k] x)
    have horb_closed : IsClosed (orb : Set P) := orb.finite_toSet.isClosed
    have hcomp_ne : ((orb : Set P)ᶜ).Nonempty := by
      by_contra hemp
      have huniv : (orb : Set P) = Set.univ := by
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp; exact hemp
      have hsingle_open : IsOpen ({x} : Set P) := by
        have hEq : ({x} : Set P) = ((orb.erase x : Finset P) : Set P)ᶜ := by
          ext y; simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase]
          have hy : y ∈ orb := by rw [← Finset.mem_coe, huniv]; trivial
          tauto
        rw [hEq]
        exact (orb.erase x).finite_toSet.isClosed.isOpen_compl
      exact hP_cantor.noIsolated x hsingle_open
    obtain ⟨m, hm | hm⟩ := hL_min x (orb : Set P)ᶜ horb_closed.isOpen_compl hcomp_ne
    · have hmod : L^[m] x = L^[m % n] x := by
        have hmul : ∀ q, L^[n * q] x = x := fun q => by
          induction q with
          | zero => rfl
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, heq, ih]
        have hdiv := Nat.div_add_mod m n
        conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hmul (m / n)]
      apply hm
      rw [hmod]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m % n, Finset.mem_range.mpr (Nat.mod_lt m hn), rfl⟩)
    · have hsymm_eq : ∀ r, L.symm^[r] x = L^[(n - r % n) % n] x := fun r => by
        have hmul : ∀ q, L.symm^[n * q] x = x := fun q => by
          have hinv : ∀ k y, L.symm^[k] (L^[k] y) = y := fun k => by
            induction k with
            | zero => intro y; rfl
            | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, L.symm_apply_apply]
          have h1 : L.symm^[n] x = x := by
            have := congrArg (L.symm^[n]) heq.symm
            rwa [hinv n x] at this
          induction q with
          | zero => rfl
          | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, h1, ih]
        have hmod_s : L.symm^[r] x = L.symm^[r % n] x := by
          have hdiv := Nat.div_add_mod r n
          conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hmul (r / n)]
        rw [hmod_s]
        by_cases hr0 : r % n = 0
        · simp [hr0]
        · have hrlt : r % n < n := Nat.mod_lt r hn
          have hrem : (n - r % n) % n = n - r % n := Nat.mod_eq_of_lt (by omega)
          rw [hrem]
          have hadd : L^[r % n] (L.symm^[r % n] x) = L^[r % n] (L^[n - r % n] x) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hrlt.le, heq]
            have : ∀ k y, L^[k] (L.symm^[k] y) = y := fun k => by
              induction k with
              | zero => intro y; rfl
              | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, L.apply_symm_apply]
            exact this (r % n) x
          exact (L.injective.iterate (r % n)) hadd
      apply hm
      rw [hsymm_eq m]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(n - m % n) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), rfl⟩)
  exact ⟨P, inferInstance, μ, L, hP_cantor, hμ_filling, hμ_total, hL_pres, hL_min, hL_aper⟩

end MinimalCenter
end Paper3
