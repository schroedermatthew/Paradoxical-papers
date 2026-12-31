import FiniteDeadlines.Intervals
import FiniteDeadlines.Comparisons

/-! # §5. Stabilization of a strict majority and the uniform upper bound -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork

variable {X : Type*} [MulAction Z X]

theorem only_one (μ : Sample Z) (x : X) (R : Setoid X) (u v : X)
    (a : 1/2 < μ.mass x (cell R u)) (b : 1/2 < μ.mass x (cell R v)) : R u v := by
  by_contra h
  have e : μ.mass x (cell R u) + μ.mass x (cell R v) ≤ 1 := by
    rw [Sample.mass,Sample.mass,← sum_add_distrib,← μ.total]
    refine sum_le_sum fun g hg => ?_
    split_ifs with c d
    · exact (h (R.trans c (R.symm d))).elim
    · simp
    · simp
    simpa using (μ.pos g hg).le
  linarith

theorem uniform_upper (x : X) (R : Setoid X) (P : ℕ → Setoid X)
    (sub : ∀ n, ∀ ⦃u v⦄, P n u v → R u v)
    (zero : ∀ y, Tendsto (fun n => (uniform n).mass x (cell R y)) atTop (nhds 0))
    (q : Bool) : entry q uniform P x ≤ 1/2 := by
  by_contra! hi
  obtain ⟨δ,p,h⟩ : ∃ δ : ℝ, 0 < δ ∧ 1/2+δ < entry q uniform P x :=
    ⟨(entry q uniform P x-1/2)/2,by linarith,by linarith⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  obtain ⟨m,b⟩ := eventually_atTop.1 ((entry_tail h).and (eventually_ge_atTop k))
  have win (n : ℕ) (hn : m ≤ n) : ∃ y, 1/2 + δ < (uniform n).mass x (cell R y) := by
    have a := (b n hn).1.trans_le
      ((uniform n).coarsen (P n) x R (sub n)).1
    obtain ⟨i,e⟩ := (uniform n).attains R x
    exact ⟨_,a.trans_eq e.symm⟩
  obtain ⟨y,s⟩ := win m le_rfl
  have stays (n : ℕ) (hn : m ≤ n) : 1/2 + δ < (uniform n).mass x (cell R y) := by
    induction n,hn using Nat.le_induction with
    | base => exact s
    | succ i l ih =>
      have r : (k:ℝ) ≤ i := Nat.cast_le.mpr (b i l).2
      have big : 1 < ((i:ℝ)+1)*δ := by
        linarith [(div_lt_iff₀ p).mp hk,mul_le_mul_of_nonneg_right r p.le]
      have hy := persist x _ i δ ih big
      obtain ⟨z,hz⟩ := win (i+1) (by omega)
      rw [cell_eq (only_one (uniform (i+1)) x R y z hy (by linarith))]
      exact hz
  obtain ⟨n,hn,e⟩ := ((eventually_ge_atTop m).and
    ((zero y).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  linarith [stays n hn]

end FiniteDeadlines.Clockwork
