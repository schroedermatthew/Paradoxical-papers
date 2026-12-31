import FiniteDeadlines.Translation
import LampDimension.Boxes

/-! # §1.1. Uniform samples with a common right Følner core -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Samples

variable {G : Type} [Group G]

def flat (Q : Finset G) (p : Q.Nonempty) : Sample G where
  support := Q
  weight g := if g ∈ Q then 1/(Q.card:ℝ) else 0
  pos _ h := by rw [ite_eq_left h];have := card_pos.mpr p; positivity
  outside _ h := ite_eq_right h
  total := by
    rw [sum_congr rfl (fun g hg => ite_eq_left hg),sum_const,nsmul_eq_mul]
    have := card_pos.mpr p
    field_simp

theorem counts (Q : Finset G) (p : Q.Nonempty) (g : G) (A : Set G) :
    (flat Q p).mass g A = (((Q.image (· * g)).filter (· ∈ A)).card:ℝ)/Q.card := by
  rw [filter_image,card_image_of_injective _ (mul_left_injective g),← sum_boole, div_eq_mul_inv, sum_mul]
  unfold Sample.mass
  change ∑ x ∈ Q, _ = _
  apply sum_congr rfl
  intro x hx
  simp [flat,smul_eq_mul,hx,ite_mul,div_eq_mul_inv]

omit [Group G] in
theorem count_gap {L A B : Finset G} (a : L ⊆ A) (b : L ⊆ B) (S : Set G) :
    ((A.filter (· ∈ S)).card:ℝ) - (B.filter (· ∈ S)).card ≤ A.card - (L.card:ℝ) := by
  have m := card_le_card (filter_subset_filter (fun x => x ∈ S) b)
  have n := card_le_card (filter_subset_filter (fun x => x ∉ S) a)
  have p := card_filter_add_card_filter_not (s := L) (fun x => x ∈ S)
  have q := card_filter_add_card_filter_not (s := A) (fun x => x ∈ S)
  have z : (A.filter (· ∈ S)).card + L.card ≤ A.card + (B.filter (· ∈ S)).card := by omega
  linarith [show ((A.filter (· ∈ S)).card:ℝ) + L.card ≤ A.card + (B.filter (· ∈ S)).card
    by exact_mod_cast z]

theorem bound {L Q : Finset G} (p : Q.Nonempty) (g : G) {ε : ℝ}
    (a : L ⊆ Q) (b : ∀ x ∈ L, x*g⁻¹ ∈ Q)
    (h : (1-ε)*(Q.card:ℝ) < L.card) : (flat Q p).small g ε := by
  intro S
  have pos : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr p
  have c : L ⊆ Q.image (· * g) :=
    fun x hx => mem_image.mpr ⟨x*g⁻¹,b x hx,inv_mul_cancel_right _ _⟩
  have lo := count_gap a c S
  have hi := count_gap c a S
  rw [card_image_of_injective _ (mul_left_injective g)] at hi
  rw [counts,counts,show Q.image (· * 1) = Q by simp,← sub_div,abs_div,abs_of_pos pos,
    div_lt_iff₀ pos,abs_lt]
  constructor <;> linarith

theorem exists_reiter [Countable G] (χ : G → ℤ) (mul : ∀ a b, χ (a*b) = χ a + χ b)
    (t : G) (ht : χ t = 1) (comm : ∀ a b, χ a = 0 → χ b = 0 → a*b = b*a) :
    ∃ μ : ℕ → Sample G, Reiter μ := by
  obtain ⟨e,onto⟩ := exists_surjective_nat G
  let T (n : ℕ) := insert 1 ((range (n+1)).image e)
  choose L Q U p h step using fun n : ℕ =>
    MajorityClock.boxes χ mul t ht comm (T n) (1/((n:ℝ)+1)) (by positivity)
  have sub (n) : L n ⊆ Q n := fun x hx =>
    by simpa using (step n 1 (mem_insert_self ..)).1 x hx
  have q (n) : (Q n).Nonempty := (p n).mono (sub n)
  refine ⟨fun n => flat (Q n) (q n),fun g ε pos => ?_⟩
  obtain ⟨j,rfl⟩ := onto g
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
  filter_upwards [eventually_ge_atTop (j+k)] with n hn
  have sm : 1/((n:ℝ)+1) < ε :=
    (one_div_le_one_div_of_le (by positivity) (by linarith [show (k:ℝ) ≤ n by exact_mod_cast (show k ≤ n by omega)])).trans_lt hk
  have inc : Q n ⊆ U n := fun x hx => by simpa using (step n 1 (mem_insert_self ..)).2 x hx
  apply bound _ _ (sub n) (step n (e j) (mem_insert_of_mem (mem_image_of_mem e
    (mem_range.mpr (show j < n+1 by omega))))).1
  have nn : 0 ≤ 1-1/((n:ℝ)+1) := sub_nonneg.mpr (by
    rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α := ℝ) n])
  have pp : 0 < ((Q n).card:ℝ) := by exact_mod_cast card_pos.mpr (q n)
  have cmp : ((Q n).card:ℝ) ≤ (U n).card := by exact_mod_cast card_le_card inc
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left sm 1) pp).trans_le
    ((mul_le_mul_of_nonneg_left cmp nn).trans (h n))

end Samples
end FiniteDeadlines
