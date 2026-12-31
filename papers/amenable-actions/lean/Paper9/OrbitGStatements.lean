import Paper9.OrbitGSeries
import Paper9.DimFinish

/-! Alternate statements with the real tolerance of (21)
and the dimension theorem inserted in the remark following G(c). -/

namespace Paper9.OrbitG
open Embed Tower

variable {G X : Type} [Group G] [Countable G] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X]
  [TotallyDisconnectedSpace X]

theorem lemma29_real (a : Amenable G) (h : FreeAE G X) (I : Finset G)
    (δ : ℝ) (pos : 0 < δ) :
    ∃ R : X → X → Prop, GTower G R ∧ ∀ x, ∀ g ∈ I,
      ((bad {y | R x y} g).ncard : ℝ) ≤ δ * {y | R x y}.ncard := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨_,Tower.diagonal,fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨n,b⟩ := exists_nat_gt (1 / δ)
    have big : 1 ≤ n * δ := ((div_lt_iff₀ pos).mp b).le
    have hn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp ((one_div_pos.mpr pos).trans b)
    obtain ⟨R,c,t⟩ := uniform_amenable a h I n hn
    refine ⟨R,c,fun x g hg => ?_⟩
    have e : (n : ℝ) * (bad {y | R x y} g).ncard ≤ {y | R x y}.ncard := by
      exact_mod_cast t x g hg
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
    rw [← mul_assoc (n : ℝ)]
    exact e.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right big (by positivity)))

theorem finite_torsion' [Nonempty X] [PerfectSpace X] (p : LocallyVirtuallyPolycyclic G)
    (few : ∀ H : Subgroup G, IsMulFG H → {g : H | IsOfFinOrder g}.Finite)
    (hm : MulAction.IsMinimal G X)
    (fix : ∀ g : G, ∀ x : X, g • x = x → IsOfFinOrder g) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  finite_torsion theorem22 p few hm fix

end Paper9.OrbitG
