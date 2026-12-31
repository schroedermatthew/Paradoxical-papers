import ExceptionalSets.Move

/-! §4.1. Charge one digit at a time, allowing it to depend on the starting point. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

theorem Move.select {b : ℕ} (hb : 0 < b) (d : ℤ_[p] → Fin b)
    (local_d : ∀ x y, y ∈ ball s x → d x = d y)
    (u : Fin b → ℤ_[p] → ℤ_[p]) (hu : ∀ j, Move T P s D (u j) k)
    (metric : Isometry (fun x => u (d x) x)) :
    Move T P s D (fun x => u (d x) x) (b*k) := by
  choose v hv act using fun j => (hu j).2
  let a (j : ℕ) : Fin b := ⟨j % b,Nat.mod_lt _ hb⟩
  refine ⟨metric,fun j => v (a j) (j/b),fun _ => hv _ _,fun x => ?_⟩
  obtain ⟨w,l,hl,ok,h⟩ := act (d x) x
  refine ⟨w,fun i => (d x).val + b * l i,?_,ok,fun y hy => ?_⟩
  · intro i hi j hj e
    exact hl hi hj (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel e))
  dsimp only
  refine ⟨by rw [← local_d x y hy]; exact (h y hy).1,fun i hi => ?_⟩
  obtain ⟨lt,dv,eq⟩ := (h y hy).2 i hi
  have small := (d x).prop
  have t := Nat.mul_le_mul_left b (show l i + 1 ≤ k from lt)
  rw [Nat.mul_succ] at t
  refine ⟨by omega,dv,?_⟩
  have e : a ((d x).val + b * l i) = d x := by
    ext; simp [a,Nat.mod_eq_of_lt small]
  rw [eq,e,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt small,zero_add]

end ExceptionalSets
