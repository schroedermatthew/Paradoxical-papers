import ExceptionalSets.Correction
import ExceptionalSets.Lift
import ExceptionalSets.Budget

/-! §4.1. One full scale change, preserving every restriction on the coarser balls. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {c i : ℕ}

def Layer (T : Pair p) (β : ℤ_[p]ˣ) (c i : ℕ) (D : ℤ_[p] → ℤ_[p] → Prop)
    (P : Program p := Program.free p) :=
  Stable (stage c i) D ∧ ∃ (d : ℤ_[p]) (f : ℤ_[p] → ℤ_[p]),
    d ≠ 0 ∧ d.valuation = stage c i ∧ Piece (stage c i) f β ∧
    Move T P (stage c i) D (fun x => x+d) (budget p c i) ∧
    Move T P (stage c i) D f (budget p c i)

theorem Layer.next (L : Layer T β c i D P)
    (near : β.val ∈ ball 2 1) (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1)
    (cv : (β.val-1).valuation = c) : Layer T β c (i+1) D P := by
  obtain ⟨st,d,f,nz,vd,h,a,b⟩ := L
  let J := 2^i
  let r := c*J
  let m := p^(r-c)
  let R := budget p c i
  let γ := (β^m).val - 1
  have one : β.val-1 ≠ 0 := sub_ne_zero.mpr fun e =>
    ord 1 one_pos (by rw [pow_one]; exact Units.ext e)
  have two : 2 ≤ c := cv ▸ val_ge_two near one
  have cr : c ≤ r := Nat.le_mul_of_pos_right _ (by unfold J; positivity)
  have jr : J ≤ r := Nat.le_mul_of_pos_left _ (by omega)
  have mp : 0 < m := pow_pos hp.out.pos _
  have ne : γ ≠ 0 := sub_ne_zero.mpr fun e => ord _ mp (Units.ext e)
  have vg : γ.valuation = r := by
    rw [show γ = β.val^(p^(r-c))-1 by simp [γ,m],val_power near ord,cv]
    omega
  let K := 4^J*(m*R)
  have all (j) (le : j ≤ J) :
      Move T P (stage c i) D (fun x => x+d*γ^j) K := by
    have w := power_shift st a (b.repeatPos st h.1 m mp) (h.iter m)
      (dvd_prec nz vd.ge) (m*R) (Nat.le_mul_of_pos_left _ mp) le_rfl j
    exact w.weaken (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) le))
  have mm : m ≤ p^r := Nat.pow_le_pow_right hp.out.pos (Nat.sub_le _ _)
  obtain ⟨ka,kb⟩ := step_budget (R := R) hp.out.two_le (show 1 ≤ r by omega) jr mm
  obtain ⟨F,hF,t⟩ := digits_move st nz vd ne vg h b all J le_rfl
  rw [Layer,stage,budget_succ]
  refine ⟨fun _ _ _ e => st (coarser (Nat.le_add_right _ _) e),d*γ^J,F,
    mul_ne_zero nz (pow_ne_zero _ ne),?_,hF,?_,t.weaken kb⟩
  · rw [PadicInt.valuation_mul nz (pow_ne_zero _ ne),PadicInt.valuation_pow,vg,vd]
  · exact ((all J le_rfl).weaken ka).refineAt (Nat.le_add_right _ _)

end ExceptionalSets
