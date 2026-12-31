import Paper8.TowerMass

/-! §7.2. Uniform averaging preserves positivity, total mass and
the strict error bound. -/

open Finset Paper8.Tower
noncomputable section
namespace Paper8.Orbit
variable {Q X : Type}

def avg (T : Finset X) (u : X → Weights Q) : Weights Q :=
  (T.card : ℝ)⁻¹ • ∑ x ∈ T, u x

lemma coord (T : Finset X) (u : X → Weights Q) (q : Q) :
    avg T u q = (T.card : ℝ)⁻¹ * ∑ x ∈ T, u x q := by
  rw [avg,FunLike.coe_smul,FunLike.coe_sum,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]

lemma prob {T : Finset X} (ne : T.Nonempty) (u : X → Weights Q)
    (pos : ∀ x q, 0 ≤ u x q) (ht : ∀ x, ∑' q, u x q = 1) :
    (∀ q, 0 ≤ avg T u q) ∧ ∑' q, avg T u q = 1 := by
  constructor
  · intro q
    rw [coord]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => pos x q)
  · simp_rw [coord]
    rw [tsum_mul_left, Summable.tsum_finsetSum (f := fun x => (u x : Q → ℝ))
      (fun x _ => (u x).memℓp.summable_of_one)]
    simp [ht,(card_pos.mpr ne).ne']

lemma avg_defect [Group Q] {T : Finset X} (ne : T.Nonempty) (u v : X → Weights Q)
    (a : Q) {δ : ℝ} (he : ∀ x ∈ T, (∑' h, |u x (a*h) - v x h|) < δ) :
    (∑' h, |avg T u (a*h) - avg T v h|) < δ := by
  let c : ℝ := (T.card : ℝ)⁻¹
  have hn : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have hp : 0 < c := inv_pos.mpr hn
  let e := Equiv.mulLeft a
  let f (x : X) (h : Q) := |u x (a*h) - v x h|
  have summ (x : X) (_ : x ∈ T) : Summable (f x) :=
    ((e.summable_iff.mpr (u x).memℓp.summable_of_one).sub
      (v x).memℓp.summable_of_one).abs
  have l : Summable (fun h => |avg T u (a*h) - avg T v h|) :=
    ((e.summable_iff.mpr (avg T u).memℓp.summable_of_one).sub
      (avg T v).memℓp.summable_of_one).abs
  refine lt_of_le_of_lt (l.tsum_le_tsum ?_ ((summable_sum summ).mul_left c)) ?_
  · intro h
    rw [coord,coord,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le
  · rw [tsum_mul_left,Summable.tsum_finsetSum summ]
    have b : (∑ x ∈ T, ∑' h, f x h) < ∑ _x ∈ T, δ :=
      sum_lt_sum_of_nonempty ne he
    apply (mul_lt_mul_of_pos_left b hp).trans_eq
    rw [sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

end Paper8.Orbit
