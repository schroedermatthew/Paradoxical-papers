import FiniteDeadlines.Stages

/-! # §5. Two exceptional digits and the two typical cells -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


def rare (x : B.X) (k : ℕ) : Finset Z :=
  (Slots (B.q k)).image fun u =>
    z (u.1 + B.bit k u.2.1 + B.bit (k+1) u.2.2 - x.val (k+2))

def red (k : ℕ) (x : B.X) := decide (last x = k+1)

theorem whole_tail {x : B.X} {k : ℕ} {g : Z} (hx : last x ≤ k)
    (short : 2*|g.toAdd| ≤ B.q (k+2)) (i : ℕ) (hi : k+2 ≤ i) :
    (g • x).val i = x.val i + g.toAdd := by
  cases i with
  | zero => omega
  | succ n =>
    exact safe x g.toAdd n (after x n (by omega)) (short.trans (B.inc.monotone hi))

theorem typical {x : B.X} {k : ℕ} {g : Z} (hx : last x ≤ k)
    (short : 2*|g.toAdd| ≤ B.q (k+2)) (out : g ∉ rare x k) :
    last (g • x) = k+1 ∨ last (g • x) = k+2 := by
  have tail := whole_tail hx short
  have lt : last (g • x) ≤ k+2 := by
    apply last_le
    intro i hi
    obtain ⟨b,e⟩ := after x i (by omega)
    exact ⟨b,by rw [tail _ (by omega),tail _ hi,e];ring⟩
  by_contra h
  have l : last (g • x) ≤ k := by omega
  obtain ⟨a,e⟩ := after (g • x) k l
  obtain ⟨b,f⟩ := after (g • x) (k+1) (by omega)
  rw [tail _ (by omega),e] at f
  have r := (g • x).property.1 k
  apply out
  refine mem_image.mpr ⟨((g • x).val k,a,b),mem_product.mpr
    ⟨mem_Icc.mpr ⟨r.1,r.2.le⟩,mem_univ _⟩,?_⟩
  apply Multiplicative.toAdd.injective
  change (g • x).val k + B.bit k a + B.bit (k+1) b - x.val (k+2) = g.toAdd
  rw [show k+1+1 = k+2 from rfl] at f
  omega

theorem join {x : B.X} {k : ℕ} {g h : Z} (hx : last x ≤ k)
    (sg : 2*|g.toAdd| ≤ B.q (k+2)) (og : g ∉ rare x k)
    (sh : 2*|h.toAdd| ≤ B.q (k+2)) (oh : h ∉ rare x k)
    (eq : red k (g • x) = red k (h • x)) : B.level (k+2) (g • x) (h • x) := by
  have a := typical hx sg og
  have b := typical hx sh oh
  simp only [red,decide_eq_decide] at eq
  refine Or.inr ⟨by omega,by omega,by omega,?_⟩
  intro i hi
  rw [whole_tail hx sh i (by omega),whole_tail hx sg i (by omega),
    whole_tail hx sh _ (by omega),whole_tail hx sg _ (by omega)]
  ring

theorem rare_bound {μ : ℕ → ℕ → Sample Z} (w : Works B μ) (x : B.X) {k n j : ℕ}
    (big : 1 ≤ k) (le : j ≤ k) (a : B.t k ≤ n) :
    ∑ i ∈ (μ j n).support.filter (· ∈ rare x k), (μ j n).weight i ≤ 1/((k:ℝ)+1) := by
  let T := (μ j n).support.filter (· ∈ rare x k)
  let c := (Slots (B.q k)).card
  have b : T.card ≤ c :=
    (card_le_card (show T ⊆ rare x k from fun _ h => (mem_filter.mp h).2)).trans card_image_le
  refine (sum_le_sum (s := T) (fun g _ => w.light k j n big le a g)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  change (T.card:ℝ)*1 / ((k+1)*((c:ℝ)+1)) ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul,mul_comm (T.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [show (T.card:ℝ) ≤ c by exact_mod_cast b])
    (by positivity)

end Plan
end FiniteDeadlines.Clockwork
