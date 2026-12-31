import RandomFinitePartitions.Results

/-! # §5. Nested cuts of successive periods -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

open Coupling.Coins

def cut (n : ℕ) (u : I) (k : ℕ) :=
  ∀ i < n, bit u i = decide ((k / 2^i) % 2 = 1)

theorem test_cut (n k) : Measurable fun u => cut n u k :=
  Measurable.forall fun i => measurable_const.imp ((measurable_bit i).eq measurable_const)

theorem probability (n k) : volume.real {u : I | cut n u k} = 1 / 2^n :=
  fair (fun i => decide ((k / 2^i) % 2 = 1)) n

theorem residue (u : I) (n : ℕ) : ∃ r < 2^n, ∀ k, cut n u k ↔ k % 2^n = r := by
  induction n with
  | zero => exact ⟨0,by simp,by simp [cut,Nat.mod_one]⟩
  | succ n ih =>
    obtain ⟨r,b,h⟩ := ih
    let M : ℕ := 2^n
    let t : ℕ := if bit u n then 1 else 0
    have l : r+M*t < 2^(n+1) := by
      rw [pow_succ]
      unfold M t
      split <;> omega
    refine ⟨_,l,fun k => ?_⟩
    have e : cut (n+1) u k ↔ cut n u k ∧ k/M%2 = t := by
      have eq : bit u n = decide (k/M%2 = 1) ↔ k/M%2 = t := by
        unfold t
        cases bit u n <;> simp
      rw [← eq]
      exact ⟨fun a => ⟨fun i hi => a i (by omega),a n (by omega)⟩,fun a i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with m|rfl
        · exact a.1 i m
        · exact a.2⟩
    rw [e,h,pow_succ]
    have c := Nat.mod_mod_of_dvd k (dvd_mul_right M 2)
    have d := Nat.mod_mul_right_div_self k M 2
    have q := Nat.div_mod_unique (a := k%(M*2)) (d := t) (c := r) (by positivity : 0 < M)
    rw [c,d,and_iff_left b,eq_comm (a := r + M*t)] at q
    exact and_comm.trans q

theorem interval (u : I) (n k : ℕ) :
    ∃ j, k < j ∧ j ≤ k+2^n ∧ cut n u j := by
  obtain ⟨r,b,h⟩ := residue u n
  let M : ℕ := 2^n
  have t : k % M < M := Nat.mod_lt _ (by positivity)
  have e := Nat.mod_add_div' k M
  change r < M at b
  by_cases l : k % M < r
  · exact ⟨r + k/M*M,by omega,by change _ ≤ k+M; omega,(h _).mpr (by
      change _ % M = _
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b])⟩
  refine ⟨r + k/M*M + M,by omega,by change _ ≤ k+M; omega,(h _).mpr ?_⟩
  change _ % M = _
  rw [Nat.add_mod_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]

end RandomFinitePartitions.Example
