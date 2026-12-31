import Paper5.Extension
import Paper5.ChargeExact

/-!
# A finite interpolation region for the probability fields of §10.4
-/

namespace Paper5.Insert
open Set Topology TopologicalSpace
open scoped Pointwise

variable {Γ : Type} [Group Γ]

/-- Integer weights changing by at most one along an edge. -/
theorem steps {S : Set Γ} (hs : S.Finite) (sym : ∀ g ∈ S, g⁻¹ ∈ S) (n : ℕ)
    {F : Set Γ} (hf : F.Finite) :
    ∃ u : Γ → ℕ, {t | u t ≠ 0}.Finite ∧ (∀ t, u t ≤ n) ∧ (∀ t ∈ F, u t = n) ∧
      ∀ t, ∀ g ∈ S, u (t*g) ≤ u t + 1 := by
  classical
  induction n generalizing F with
  | zero => exact ⟨fun _ => 0,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,hb,he,hg⟩ := ih (hf.union (hf.mul hs))
    let v := fun t => if t ∈ F then n+1 else u t
    refine ⟨v,(hf.union hu).subset ?_,?_,fun t ht => ite_eq_left ht,?_⟩
    · intro x hx
      by_cases h : x ∈ F
      · exact Or.inl h
      · exact Or.inr (by simpa [v,h] using (show v x ≠ 0 from hx))
    · intro x
      unfold v
      split
      · exact le_rfl
      · exact Nat.le_succ_of_le (hb x)
    intro t g h
    unfold v
    split
    · next htg =>
        have ht : t ∈ F * S := by simpa using Set.mul_mem_mul htg (sym g h)
        rw [he t (.inr ht)]
        split <;> omega
    · split
      · exact le_trans (hb _) (by omega)
      · exact hg t g h

theorem ramp {S F : Set Γ} (hs : S.Finite) (sym : ∀ g ∈ S, g⁻¹ ∈ S)
    (hf : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Γ → ℝ, {t | u t ≠ 0}.Finite ∧ (∀ t, u t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ F, u t = 1) ∧ ∀ t, ∀ g ∈ S, |u (t*g) - u t| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨v,hv,hb,he,hg⟩ := steps hs sym (n+1) hf
  let d := ((n+1 : ℕ) : ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun t => v t / d, hv.subset ?_,fun t => ⟨div_nonneg (by positivity) hd.le,?_⟩,?_,?_⟩
  · intro x hx
    exact fun h => hx (by simp [show v x = 0 from h])
  · exact (div_le_one hd).mpr (by unfold d; exact_mod_cast hb t)
  · intro t ht
    change (v t : ℝ) / d = 1
    rw [he _ ht]
    exact div_self hd.ne'
  · intro t g h
    have h₁ : (v (t*g) : ℝ) ≤ v t + 1 := by exact_mod_cast hg t g h
    have h₂ := hg (t*g) g⁻¹ (sym g h)
    rw [mul_inv_cancel_right] at h₂
    have h₃ : (v t : ℝ) ≤ v (t*g) + 1 := by exact_mod_cast h₂
    rw [← sub_div,abs_div,abs_of_pos hd]
    exact le_trans (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hd.le)
      (show (1:ℝ)/d ≤ ε by simpa [d] using hn.le)

noncomputable def blend (t : ℝ) (p x : LOne Γ) := t • p + (1-t) • x

theorem error_blend {s : Γ} {t u δ ε : ℝ} {p q x y : LOne Γ}
    (hq : q.IsProb) (hy : y.IsProb)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : |u - t| ≤ ε)
    (h₁ : ‖q - LOne.move s p‖ ≤ δ) (h₂ : ‖y - LOne.move s x‖ ≤ δ) :
    ‖blend u q y - LOne.move s (blend t p x)‖ ≤ δ + 2 * ε := by
  have he : blend u q y - LOne.move s (blend t p x) =
      (t • (q - LOne.move s p) + (1-t) • (y - LOne.move s x)) + (u-t) • (q-y) := by
    simp only [blend,map_add,map_smul]
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ht.1,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2)]
  · rw [norm_smul, Real.norm_eq_abs,mul_comm (2:ℝ)]
    apply mul_le_mul hu _ (norm_nonneg _) ((abs_nonneg _).trans hu)
    exact (norm_sub_le q y).trans (by rw [hq.2,hy.2]; norm_num)

/-- Using probabilities within ε at the two endpoints costs at most 2ε. -/
theorem rounded_error {s : Γ} {δ ε : ℝ} {p q x y : LOne Γ}
    (hp : ‖p - x‖ ≤ ε) (hq : ‖q - y‖ ≤ ε) (h : ‖q - LOne.move s p‖ ≤ δ) :
    ‖y - LOne.move s x‖ ≤ δ + 2 * ε := by
  have h₁ : ‖LOne.move s (p-x)‖ ≤ ‖p-x‖ :=
    ((LOne.hasSum_norm (LOne.moveLinear s (p-x))).unique
      ((Equiv.mulLeft s⁻¹).hasSum_iff.mpr (LOne.hasSum_norm (p-x)))).le
  have he : y - LOne.move s x = (q - LOne.move s p) + (y-q) + LOne.move s (p-x) := by
    rw [map_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev q y] at hq
  linarith [norm_add_le (q - LOne.move s p) (y-q)]

end Paper5.Insert
