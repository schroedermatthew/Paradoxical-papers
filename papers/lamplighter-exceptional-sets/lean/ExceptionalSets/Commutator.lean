import ExceptionalSets.Piece
import Mathlib.Tactic.LinearCombination

/-! §4.1. A commutator realizes one more power of the difference of slopes. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {d : ℤ_[p]}

theorem shift_repeat (d : ℤ_[p]) (n : ℕ) :
    (fun x => x+d)^[n] = (fun x => x+(n:ℤ_[p])*d) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Function.iterate_succ',ih]
    funext x
    simp [add_mul,add_assoc]

theorem commutator (st : Stable s D) (a : Move T P s D (fun x => x+d) k)
    (b : Move T P s D f m) (h : Piece s f β) (dv : (p:ℤ_[p])^s ∣ d) :
    Move T P s D (fun x => x+d*(β.val-1)) ((m+k)+m+k) := by
  obtain ⟨g,hg⟩ := h.onto.hasRightInverse
  have t := b.inverse st h.1 hg
  have ng : Near s g := by
    intro x
    have e := h.1 (g x)
    rw [hg x] at e
    exact (show PadicInt.toZModPow s x = PadicInt.toZModPow s (g x) from e).symm
  have u := shift_near dv
  have r := a.inverse (g := fun x => x-d) st u (fun x => sub_add_cancel _ _)
  have w := ((t.join a st ng).join b st (u.comp ng)).join r st (h.1.comp (u.comp ng))
  convert w using 1
  funext x
  simp only [Function.comp_apply]
  have e := h.2 (g x) _ (u (g x))
  rw [add_sub_cancel_left,hg x] at e
  linear_combination -e

theorem power_shift (st : Stable s D) (a : Move T P s D (fun x => x+d) k)
    (b : Move T P s D f m) (h : Piece s f β) (dv : (p:ℤ_[p])^s ∣ d)
    (L : ℕ) (ka : k ≤ L) (mb : m ≤ L) (j : ℕ) :
    Move T P s D (fun x => x+d*(β.val-1)^j) (4^j*L) := by
  induction j with
  | zero => simpa using a.weaken ka
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    have t := commutator st ih b h (dvd_mul_of_dvd_left dv _)
    apply t.weaken
    have e : L ≤ 4^j * L := Nat.le_mul_of_pos_left L (by positivity)
    rw [pow_succ',mul_assoc]
    omega

end ExceptionalSets
