import FiniteDeadlines.LastBad

/-! # §5. Embed the binary space by the two good digits -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


variable (B : Plan)

def digits (u : ℕ → Bool) (n : ℕ) := ∑ i ∈ range n, B.bit i (u i)

theorem digits_step (u : ℕ → Bool) (n : ℕ) :
    B.digits u (n+1) = B.digits u n + B.bit n (u n) := sum_range_succ _ _

theorem digits_ok (u : ℕ → Bool) : B.digits u ∈ B.space := by
  refine ⟨fun i => ?_,fun i => ?_,0,fun i _ => ⟨u i,B.digits_step u i⟩⟩
  · induction i with
    | zero =>
      have a := B.positive 0
      simp only [digits,range_zero,sum_empty]
      omega
    | succ k ih =>
      rw [digits_step]
      have := B.jump (i := k) (u k)
      have := B.positive k
      have := B.growth k
      change -(B.q (k+1)) ≤ _ ∧ _ < B.q (k+1)
      omega
  rw [digits_step,add_sub_cancel_left]
  unfold bit
  split <;> simp

def code (u : ℕ → Bool) : B.X := ⟨B.digits u,B.digits_ok u⟩

instance : Nonempty B.X := ⟨B.code (fun _ => false)⟩

theorem m_code : Measurable B.code := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro n
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (B.bit i)).comp (measurable_pi_apply i)

theorem code_inj : Function.Injective B.code := by
  intro u v e
  have a (i : ℕ) : B.digits u i = B.digits v i := congrArg (fun x : B.X => x.val i) e
  funext i
  have b := a (i+1)
  rw [digits_step,digits_step,a i] at b
  have d := add_left_cancel b
  have := B.positive i
  cases f : u i <;> cases g : v i <;> simp_all [bit]

theorem code_orbit (u v : ℕ → Bool) (k : ℕ) (e : ∀ i ≥ k, u i = v i) :
    MulAction.orbitRel Z B.X (B.code v) (B.code u) := by
  have a : same k (B.code u) (B.code v) := by
    intro i hi
    change B.digits v i - B.digits u i = B.digits v k - B.digits u k
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [digits_step,digits_step,e i hi]
      omega
  exact ⟨_,same_move a⟩

end Plan
end FiniteDeadlines.Clockwork
