import ExceptionalSets.Piece
import ExceptionalSets.Select

/-! §4.1. Correct a piecewise affine map by one digit. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {d : ℤ_[p]}

theorem fit_digit {a : ℕ} (hd : d ≠ 0) (val : d.valuation = s) (x y : ℤ_[p])
    (close : y ∈ ball s x) :
    ∃ b : Fin (p^a), y + (b.val:ℤ_[p])*d ∈ ball (s+a) x := by
  have dv := (residue _ _ _).mp close
  obtain ⟨t,et⟩ : d ∣ x-y := by
    rw [PadicInt.unitCoeff_spec hd,val]
    refine (mul_dvd_mul (show (PadicInt.unitCoeff hd).val ∣ 1 from (Units.isUnit _).dvd) dvd_rfl).trans ?_
    rw [one_mul]
    exact dvd_neg.mp (by rwa [neg_sub])
  let b := PadicInt.toZModPow a t
  have same : (b.val:ℤ_[p]) ∈ ball a t := by
    unfold ball
    simp [b]
  refine ⟨⟨b.val,b.val_lt⟩,?_⟩
  rw [residue,pow_add]
  have e := mul_dvd_mul (dvd_prec hd val.ge) ((residue _ _ _).mp same)
  convert e using 1
  dsimp only
  linear_combination -et

theorem choose_digit {a : ℕ} (hd : d ≠ 0) (val : d.valuation = s) (h : Piece s f β) :
    ∃ b : ℤ_[p] → Fin (p^a), (∀ x y, y ∈ ball (s+a) x → b x = b y) ∧
      Piece (s+a) (fun x => f x + ((b x).val:ℤ_[p])*d) β := by
  let z (x : ℤ_[p]) : ℤ_[p] := (PadicInt.toZModPow (s+a) x).val
  have hz (x) : z x ∈ ball (s+a) x := by simp [ball,z]
  choose j hj using fun x => fit_digit (a := a) hd val x (f x) (h.1 x)
  have same (x y) (e : y ∈ ball (s+a) x) : j (z x) = j (z y) := by
    unfold z
    rw [show PadicInt.toZModPow (s+a) y = PadicInt.toZModPow (s+a) x from e]
  refine ⟨j ∘ z,same,fun x => ?_,fun x y e => ?_⟩
  · have step := (metric_ball h.metric).mpr (hz x)
    have t := hj (z x)
    rw [same_ball (hz x)] at t
    change PadicInt.toZModPow (s+a) _ = PadicInt.toZModPow (s+a) x at t ⊢
    rw [map_add] at t ⊢
    rw [← (show PadicInt.toZModPow (s+a) (f (z x)) = PadicInt.toZModPow (s+a) (f x) from step)]
    exact t
  · simp only [Function.comp_apply,same x y e,add_sub_add_right_eq_sub]
    exact h.2 _ _ (coarser (by omega) e)

end ExceptionalSets
