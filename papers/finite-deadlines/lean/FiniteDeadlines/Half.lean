import FiniteDeadlines.Strata
import FiniteDeadlines.TwoCells
import FiniteDeadlines.Winner

/-! # §5. The two half bounds on a common sequence of stages -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


variable {μ : ℕ → ℕ → Sample Z} (w : Works B μ)
include w

theorem interval (x : B.X) (q : Bool) {j n k : ℕ}
    (big : 1 ≤ k) (lo : j ≤ k) (good : last x ≤ k)
    (a : B.t k ≤ n) (b : n < B.t (k+1)) :
    1/2 - 1/((k:ℝ)+1) ≤ score q (μ j n) (B.stage n) x := by
  have s := w.short (k+1) j n (by omega) b
  have tick : B.tick n = k+1 := le_antisymm (Nat.find_min' (B.past n) b)
    (tick_gt a)
  rw [stage,tick]
  exact two_cells (μ j n) (B.level (k+2)) x (red k) (rare x k)
    (fun g m r h u v => join good (s g m) r (s h u) v) _ (rare_bound w x big lo a) q

theorem half (x : B.X) (j : ℕ) (q : Bool) : 1/2 ≤ entry q (μ j) B.stage x := by
  by_contra! low
  obtain ⟨k,l⟩ := exists_nat_one_div_lt (sub_pos.mpr low)
  have hi : ∀ᶠ n in atTop, score q (μ j n) (B.stage n) x ≤ 1 :=
    Eventually.of_forall (fun n => (score_range q _ _ _).2.1.trans (score_range q _ _ _).2.2)
  apply (show entry q (μ j) B.stage x < 1/2-1/((k:ℝ)+1) by linarith).not_ge
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hi)
  filter_upwards [eventually_ge_atTop (B.t (k+j+last x+1))] with n hn
  have a := tick_gt hn
  have b : n < B.t (B.tick n) := Nat.find_spec (B.past n)
  let i := B.tick n-1
  have hi : i+1 = B.tick n := by unfold i;omega
  have c : B.t i ≤ n := le_of_not_gt (Nat.find_min (B.past n)
    (show i < B.tick n by omega))
  rw [← hi] at b
  refine le_trans ?_ (interval w x q (by omega) (by omega) (by omega) c b)
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k+1 ≤ i+1 by omega))

omit w in
theorem zero_class {σ : ℕ → Sample Z} (h : Light σ) (x y : B.X) :
    Tendsto (fun n => (σ n).mass x (cell B.unionR y)) atTop (nhds 0) :=
  vanishes h x (free x) _ (finite_union y)

omit w in
theorem uniform_ceiling (x : B.X) (q : Bool) : entry q uniform B.stage x ≤ 1/2 :=
  uniform_upper x B.unionR B.stage (fun n _ _ e => ⟨n,e⟩) (zero_class light_uniform x) q

end Plan
end FiniteDeadlines.Clockwork
