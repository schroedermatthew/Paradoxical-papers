import SubexponentialRanks.Sparse

/-! # §4. A potential for the number of marks on predictor runs

Take the supremum of the excess over all initial segments. Lemma 2(ii)
bounds this between zero and two. A wrong prediction can therefore
increase this potential by at most two, paid by twice the score inequality.
-/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Marking
variable {X : Type}

def point (p : X → Prop) (x : X) : ℝ := if p x then 1 else 0

theorem potential {P : X → X} {L : ℕ} {M : X → Prop}
    (h : ∀ x n, number M (fun j => P^[j] x) n ≤ (n:ℝ)/L + 2) :
    ∃ V : X → ℝ, (∀ x, 0 ≤ V x) ∧ (∀ x, V x ≤ 2) ∧
    ∀ x, point M x ≤ 1/(L:ℝ) + V x - V (P x) := by
  let d (x : X) (n : ℕ) := number M (fun j => P^[j] x) n - n/(L:ℝ)
  let V (x : X) := ⨆ n, d x n
  have b (x : X) (n : ℕ) : d x n ≤ 2 := by unfold d; linarith [h x n]
  have l (x : X) (n : ℕ) : d x n ≤ V x := le_ciSup (show BddAbove (range (d x)) from
    ⟨2,by rintro _ ⟨i,rfl⟩; exact b x i⟩) n
  refine ⟨V,fun x => le_trans ?_ (l x 0),fun x => ciSup_le (b x),?_⟩
  · simp [d,number]
  intro x
  rw [le_sub_comm]
  apply ciSup_le
  intro n
  have q := l x (n+1)
  unfold d number at q ⊢
  rw [Finset.sum_range_succ',Nat.cast_add,Nat.cast_one,add_div] at q
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at q
  unfold point
  linarith!

theorem windows (a b : ℕ → ℝ) (n J : ℕ) (h : ∀ j, 0 ≤ b j)
    (w : ∀ j, a j ≤ ∑ t ∈ Finset.range J, b (t+j)) :
    (∑ j ∈ Finset.range n, a j) ≤ J * ∑ j ∈ Finset.range (n+J), b j := by
  refine (Finset.sum_le_sum (fun j _ => w j)).trans ?_
  rw [Finset.sum_comm]
  have step (t) (ht : t ∈ Finset.range J) :
      ∑ j ∈ Finset.range n, b (t+j) ≤ ∑ j ∈ Finset.range (n+J), b j := by
    have ts := Finset.mem_range.mp ht
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show t+n ≤ n+J by omega)) (fun j _ _ => h j))
    rw [Finset.sum_range_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => h _))
  simpa using Finset.sum_le_sum step

theorem missed_bound {P : X → X} {M S : X → Prop} {J : ℕ}
    (hit : ∀ x, S x → ∃ i, i ≤ J ∧ M (P^[i] x)) (z : ℕ → X)
    (avoid : ∀ j, ¬ M (z j)) {ε : ℝ} {H : X → ℝ}
    (positive : ∀ x, 0 ≤ H x)
    (score : ∀ j, H (z (j+1)) - H (z j) ≤ ε - (if z (j+1) = P (z j) then 0 else 1))
    (n : ℕ) : number S z n ≤ (J:ℝ) * (ε * (n+(J:ℝ)) + H (z 0)) := by
  let b (t) : ℝ := if z (t+1) = P (z t) then 0 else 1
  have pos (t) : 0 ≤ b t := by unfold b; split <;> simp
  have cost : (∑ j ∈ Finset.range (n+J), b j) ≤ ε * (n+(J:ℝ)) + H (z 0) := by
    have t := Finset.sum_le_sum (s := Finset.range (n+J)) (fun j _ => score j)
    rw [Finset.sum_range_sub (fun j => H (z j)),Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,Nat.cast_add] at t
    unfold b
    linarith [positive (z (n+J))]
  refine le_trans (windows (fun j => point S (z j)) b n J pos ?_)
    (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))
  intro j
  by_cases a : S (z j)
  · obtain ⟨i,l,m⟩ := hit _ a
    have miss : ∃ t < J, z (t+j+1) ≠ P (z (t+j)) := by
      by_contra! no
      have eq (k : ℕ) (h : k ≤ J) : z (k+j) = P^[k] (z j) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_add,no k (by omega),ih (by omega),Function.iterate_succ_apply']
      exact avoid (i+j) (by rw [eq i l]; exact m)
    obtain ⟨t,l,e⟩ := miss
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => b (t+j))
      (fun _ _ => pos _) (Finset.mem_range.mpr l))
    simp [point,a,b,e]
  simp only [point,ite_eq_right a]
  exact Finset.sum_nonneg (fun _ _ => pos _)

end Marking
end SubexponentialRanks
