import FiniteDeadlines.Atoms

/-! # §5. Uniform samples on zero through n -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork


def line (i : ℕ) := z (i:ℤ)

theorem line_injective : Function.Injective line := fun _ _ e =>
  Int.ofNat_inj.mp (Multiplicative.ofAdd.injective e)

def uniform (n : ℕ) : Sample Z where
  support := (range (n+1)).image line
  weight g := if g ∈ (range (n+1)).image line then 1/((n:ℝ)+1) else 0
  pos := by intro g h;rw [ite_eq_left h];positivity
  outside := by intro g h;rw [ite_eq_right h]
  total := by
    rw [sum_congr rfl (fun g hg => ite_eq_left hg),sum_const,
      card_image_of_injective _ line_injective,card_range,nsmul_eq_mul]
    push_cast
    field_simp

theorem light_uniform : Light uniform := by
  intro ε pos
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
  filter_upwards [eventually_ge_atTop k] with n ge
  intro g
  unfold uniform
  simp only
  split
  · exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ ge)).trans hk.le
  exact pos.le

variable {X : Type*} [MulAction Z X]

def Hits (x : X) (C : Set X) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), if line i • x ∈ C then 1 else 0

theorem uniform_mass (n : ℕ) (x : X) (C : Set X) :
    (uniform n).mass x C = Hits x C n / (n+1) := by
  rw [Sample.mass,Hits,div_eq_mul_inv,sum_mul]
  change ∑ g ∈ (range (n+1)).image line, _ = _
  rw [sum_image (line_injective.injOn)]
  apply sum_congr rfl
  intro i hi
  by_cases mem : line i • x ∈ C
  · simp only [ite_eq_left mem,uniform,ite_eq_left (mem_image_of_mem line hi),div_eq_mul_inv]
  simp [mem]

theorem change_le (x : X) (C : Set X) (n : ℕ) :
    |(uniform (n+1)).mass x C - (uniform n).mass x C| ≤ 1/((n:ℝ)+2) := by
  let b : ℝ := if line (n+1) • x ∈ C then 1 else 0
  have eq : (uniform (n+1)).mass x C - (uniform n).mass x C =
      (b - (uniform n).mass x C)/((n:ℝ)+2) := by
    have a : Hits x C (n+1) = Hits x C n + b := by
      unfold Hits
      rw [sum_range_succ _ (n+1)]
    rw [uniform_mass,uniform_mass,a,Nat.cast_succ,add_assoc (n:ℝ),one_add_one_eq_two]
    field_simp
    ring
  have lo := (uniform n).mass_nonneg x C
  have hi : (uniform n).mass x C ≤ 1 := by
    rw [← (uniform n).total]
    apply sum_le_sum
    intro g hg
    split
    · exact le_rfl
    exact ((uniform n).pos g hg).le
  rw [eq,abs_div,abs_of_pos (show 0 < (n:ℝ)+2 by positivity)]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by unfold b;split <;> constructor <;> linarith))
    (by positivity)

theorem persist (x : X) (C : Set X) (n : ℕ) (δ : ℝ)
    (mass : 1/2 + δ < (uniform n).mass x C) (large : 1 < ((n:ℝ)+1) * δ) :
    1/2 < (uniform (n+1)).mass x C := by
  have p : 0 < δ := by
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)+1 by positivity) e]
  have a : 1/((n:ℝ)+2) < δ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith [(abs_le.mp (change_le x C n)).1]

end FiniteDeadlines.Clockwork
