import ExceptionalSets.Move
import Mathlib.Data.Fintype.BigOperators

/-! §4.2. Finite counting at a common refinement of the marked balls. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

theorem ball_digit {n N : ℕ} {x y : Fin (p^N)}
    (close : (x.val:ℤ_[p]) ∈ ball n y.val)
    (same : x.val / p^n = y.val / p^n) : x = y := by
  change PadicInt.toZModPow n (x.val:ℤ_[p]) = PadicInt.toZModPow n (y.val:ℤ_[p]) at close
  rw [map_natCast,map_natCast] at close
  have eq := congrArg ZMod.val close
  rw [ZMod.val_natCast,ZMod.val_natCast] at eq
  apply Fin.ext
  exact (Nat.mod_add_div x.val (p^n)).symm.trans (by rw [eq,same,Nat.mod_add_div])

variable {ι : Type} [Fintype ι] (N : ℕ) (n k : ι → ℕ) (x : ι → ℤ_[p])
    (v : ∀ i, Bool × Fin (k i) → ℤ_[p] → ℤ_[p])

theorem charge_cards (le : ∀ i, n i ≤ N) (met : ∀ i j, Isometry (v i j))
    (cover : ∀ y, ∃ i j, v i j y ∈ ball (n i) (x i)) :
    p^N ≤ ∑ i, 2*k i*p^(N-n i) := by
  choose b t hit using cover
  let z (i : Fin (p^N)) : ℤ_[p] := i.val
  let d (i : Fin (p^N)) := b (z i)
  let r (i : Fin (p^N)) : Fin (p^(N-n (d i))) := ⟨i.val / p^n (d i),by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _),← pow_add,Nat.sub_add_cancel (le _)]
    exact i.prop⟩
  let g (i : Fin (p^N)) : Σ a, (Bool × Fin (k a)) × Fin (p^(N-n a)) :=
    ⟨d i,t (z i),r i⟩
  have inj : Function.Injective g := by
    intro i j eq
    have h := congrArg (fun y : Σ a, (Bool × Fin (k a)) × Fin (p^(N-n a)) =>
      v y.1 y.2.1) eq
    change v (d i) (t (z i)) = v (d j) (t (z j)) at h
    have ha : d i = d j := congrArg Sigma.fst eq
    have l : v (d i) (t (z i)) (z i) ∈ ball (n (d i)) (x (d i)) := hit _
    rw [h,ha,← same_ball (show v (d j) (t (z j)) (z j) ∈ ball (n (d j)) (x (d j)) from
      hit _)] at l
    apply ball_digit ((metric_ball (met _ _)).mp l)
    have u := congrArg (fun y : Σ a, (Bool × Fin (k a)) × Fin (p^(N-n a)) =>
      y.2.2.val) eq
    change i.val / p^n (d i) = j.val / p^n (d j) at u
    rwa [ha] at u
  have h := Fintype.card_le_of_injective g inj
  simpa only [Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool] using h

end ExceptionalSets
