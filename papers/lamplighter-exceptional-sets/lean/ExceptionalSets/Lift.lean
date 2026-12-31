import ExceptionalSets.Piece

/-! §4.1. Raising to p increases the valuation by one. The stronger
initial congruence of Lemma 3 allows one proof for every prime. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

theorem val_ge_two {x : ℤ_[p]} (e : x ∈ ball 2 1) (ne : x-1 ≠ 0) :
    2 ≤ (x-1).valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation _ ne _).mp
    (Ideal.mem_span_singleton.mpr ((residue _ _ _).mp e))

theorem val_step {x : ℤ_[p]} (e : x ∈ ball 2 1) (ne : x-1 ≠ 0) :
    (x^p-1).valuation = (x-1).valuation + 1 := by
  let y := ∑ i ∈ Finset.range p, x^i
  have fix : PadicInt.toZModPow 2 x = 1 := by
    simpa using (show PadicInt.toZModPow 2 x = PadicInt.toZModPow 2 1 from e)
  have eq : y ∈ ball 2 (p:ℤ_[p]) := by simp [ball,y,map_sum,fix]
  have np := (NeZero.ne (p:ℤ_[p]))
  have bad : ¬(p:ℤ_[p])^2 ∣ (p:ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ np _,
      PadicInt.valuation_p]
    decide
  have nd : ¬(p:ℤ_[p])^2 ∣ y := by
    intro dv
    apply bad
    simpa using dvd_sub dv ((residue _ _ _).mp eq)
  have ny : y ≠ 0 := fun h => nd (by rw [h]; exact dvd_zero _)
  have dv : (p:ℤ_[p])^1 ∣ y := by
    have t := (residue _ _ _).mp (coarser (by decide : 1 ≤ 2) eq)
    rw [pow_one] at t
    simpa using dvd_add t (dvd_refl (p:ℤ_[p]))
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ ny _] at dv nd
  have v : y.valuation = 1 := by omega
  rw [← geom_sum_mul,PadicInt.valuation_mul ny ne,v,add_comm]

theorem val_power {β : ℤ_[p]ˣ} (e : β.val ∈ ball 2 1)
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (i : ℕ) :
    (β.val^(p^i)-1).valuation = (β.val-1).valuation+i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ne : β.val^(p^i)-1 ≠ 0 :=
      sub_ne_zero.mpr (fun eq => ord _ (pow_pos hp.out.pos i) (Units.ext (by simpa)))
    have near : β.val^(p^i) ∈ ball 2 1 := by
      change PadicInt.toZModPow 2 _ = PadicInt.toZModPow 2 _
      rw [map_pow,show PadicInt.toZModPow 2 β.val = PadicInt.toZModPow 2 1 from e,
        map_one,one_pow]
    rw [pow_succ,pow_mul,val_step near ne,ih,add_assoc]

end ExceptionalSets
