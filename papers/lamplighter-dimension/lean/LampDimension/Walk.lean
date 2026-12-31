import LampDimension.Push

/-! §3. Extend the description injection from a single letter to the ball. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

theorem push_word {g : W} (word : short s g) (le : h+s ≤ m) :
    Push m h r s g := by
  induction s generalizing g h r with
  | zero =>
    obtain ⟨w,l,_,rfl⟩ := word
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l)
    subst w
    exact ⟨id,Function.injective_id,fun x hx => by simp [hx]⟩
  | succ s ih =>
    obtain ⟨w,l,ok,rfl⟩ := word
    rw [add_comm s]
    cases w with
    | nil =>
      have t := (push_shift (h := h) (r := r) (m := m) (t := 0) (by decide) (by decide)).mul
        (ih (short_one _) (by omega))
      rw [mul_one] at t
      exact t
    | cons g w =>
      have h₁ : Push m h r 1 g := by
        rcases ok g (by simp) with rfl|rfl|rfl|rfl
        · exact push_lamp (by omega) true
        · exact push_lamp (by omega) false
        · exact push_shift (by decide) (by decide)
        have eq : (T 1)⁻¹ = T (-1) :=
          inv_eq_of_mul_eq_one_right (by rw [← T_add]; norm_num; rfl)
        rw [eq]
        exact push_shift (by decide) (by decide)
      exact h₁.mul (ih ⟨w,Nat.le_of_succ_le_succ l,fun v hv => ok v (by simp [hv]),rfl⟩
        (by omega))

end LampDimension.Routes
