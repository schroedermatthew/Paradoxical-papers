import Paper8.RankFactor
import Mathlib.GroupTheory.Solvable

/-! §7.4. Reverse the derived series of a solvable kernel. Each term
is characteristic in the kernel, hence normal in the ambient group.
Each step gives an abelian layer satisfying both algebraic bounds. -/

open TensorProduct
open scoped IsMulCommutative
namespace Paper8

theorem solvable_chain {G : Type} [Group G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    {r : ℕ} (h : PruferBound N r) (P : Subgroup G → Prop) (base : P ⊥)
    (step : ∀ (M B : Subgroup G) [_n : M.Normal] [B.Normal],
      M ≤ B → B ≤ N →
      (∃ _ : IsMulCommutative (B.map (QuotientGroup.mk' M)),
        FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive (B.map (QuotientGroup.mk' M))) ∧
          TorsionOrbits (B.map (QuotientGroup.mk' M))) → P M → P B) :
    P N := by
  let D (i : ℕ) := (Subgroup.derivedSeries N i).map N.subtype
  have normal (i : ℕ) : (D i).Normal := by unfold D; infer_instance
  have advance (i : ℕ) : P (D (i+1)) → P (D i) := by
    let M := D (i+1)
    let B := D i
    let : M.Normal := normal (i+1)
    let : B.Normal := normal i
    let q := QuotientGroup.mk' M
    have sub : B ≤ N := Subgroup.map_subtype_le _
    have comm : IsMulCommutative (B.map q) := by
      apply Subgroup.commutator_self_eq_bot_iff.mp
      rw [← Subgroup.map_commutator]
      have eq : ⁅B,B⁆ = M := by
        unfold M B D
        rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator]
      rw [eq]
      exact M.map_eq_bot_iff.mpr (by rw [show q = QuotientGroup.mk' M from rfl,QuotientGroup.ker_mk'])
    have le : M ≤ B := Subgroup.map_mono
      (Subgroup.derivedSeries_antitone N (Nat.le_succ i))
    exact step M B le sub ⟨comm,h.factor B sub q⟩
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := N)
  have reduce : ∀ i, P (D i) → P N := by
    intro i
    induction i with
    | zero => simp [D,Subgroup.map_top,Subgroup.range_subtype]
    | succ i ih => exact fun hp => ih (advance i hp)
  apply reduce n
  simpa [D,hn] using base

end Paper8
