import LampSpeed.StripRank

/-! §2, Lemma 2. Each cleared generator contributes a bounded number
of free-coordinate writes within a fixed enlargement of the interval. -/

open Finset LaurentPolynomial
namespace LampSpeed.Strip

variable {N : Type} [AddCommGroup N] [Module R N] {r b : ℕ}

theorem Written.sum {ι : Type} (s : Finset ι) {gen : Fin r → N} {a : ℤ} {m : ℕ}
    {L : ι → ℕ} {x : ι → N} (h : ∀ i ∈ s, Written gen a m (L i) (x i)) :
    Written gen a m (∑ i ∈ s, L i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Written.zero _ _ _ _
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

private def Cost (e : Fin b → N) (x : N) : Prop :=
  ∃ c : ℕ, ∀ d : ℕ, c ≤ d → ∀ (a : ℤ) (m : ℕ) (h t : ℤ), a ≤ h → h < a+m →
    Written e (a-d) (m+2*d) (c * t.natAbs) (t • ((T h : R) • x))

private theorem cost_add {e : Fin b → N} {x y : N}
    (hx : Cost e x) (hy : Cost e y) : Cost e (x+y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨f, hf⟩ := hy
  refine ⟨c+f, ?_⟩
  intro d hd a m h t hl hu
  rw [smul_add, smul_add, Nat.add_mul]
  exact (hc d (by omega) a m h t hl hu).add (hf d (by omega) a m h t hl hu)

private theorem cost_term (e : Fin b → N) (j : Fin b) (p : R) : Cost e (p • e j) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul]; exact cost_add hp hq
  | C_mul_T i z =>
    refine ⟨i.natAbs + z.natAbs, ?_⟩
    intro d hd a m h t hl hu
    rw [mul_smul, eq_intCast C, Int.cast_smul_eq_zsmul,
      smul_comm (T h : R) z, ← mul_smul t z, ← mul_smul, ← T_add]
    refine (Written.single e (a-d) (m+2*d) (h+i) j (t*z) (by omega) (by omega)).mono ?_
    rw [Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem cost_span (e : Fin b → N) (x : N) (hx : x ∈ freeSpan e) : Cost e x := by
  obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  suffices ∀ s : Finset (Fin b), Cost e (∑ j ∈ s, f j • e j) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0, fun d _ a m h t _ _ => by simp only [smul_zero]; exact Written.zero _ _ _ _⟩
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact cost_add (cost_term e j (f j)) ih

/-- One finite constant works simultaneously for every height and write budget. -/
theorem free_cost (gen : Fin r → N) (e : Fin b → N) (Q : R)
    (hq : ∀ j, Q • gen j ∈ freeSpan e) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (a : ℤ) (m L : ℕ) (z : N), Written gen a m L z →
      Written e (a-c) (m+2*c) (c*L) (Q • z) := by
  have hf (j : Fin r) := cost_span e _ (hq j)
  unfold Cost at hf
  choose t ht using hf
  obtain ⟨d, hd⟩ := Finite.exists_le t
  let c := d+1
  refine ⟨c, Nat.succ_pos _, ?_⟩
  rintro a m L _ ⟨w, hw, rfl⟩
  have h (i : ℕ) (hi : i ∈ range m) (j : Fin r) :
      Written e (a-c) (m+2*c) (c*(w i j).natAbs)
        (Q • (w i j • ((T (a+i) : R) • gen j))) := by
    have htc : t j ≤ c := (hd j).trans (Nat.le_succ _)
    rw [smul_comm Q (w i j), smul_comm Q (T (a+i) : R)]
    exact (ht j c htc a m (a+i) (w i j) (by omega)
      (by have := mem_range.mp hi; omega)).mono (Nat.mul_le_mul_right _ htc)
  simp only [smul_sum]
  apply Written.mono _ (Nat.mul_le_mul_left c hw)
  simp only [mul_sum]
  exact Written.sum _ fun i hi => Written.sum _ fun j _ => h i hi j

/-- Projection to the quotient does not increase the number of writes
or the interval in which they occur. -/
theorem Written.project {gen : Fin r → N} {a : ℤ} {m L : ℕ} {z : N}
    (hz : Written gen a m L z) (U : Submodule R N) :
    Written (fun j => U.mkQ (gen j)) a m L (U.mkQ z) := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, by simp only [map_sum, map_zsmul, map_smul]⟩

end LampSpeed.Strip
