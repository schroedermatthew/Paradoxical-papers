import Paper7.BandSample

/-! # Paper 7, §12.2. Arbitrary choices at the zero children

The function ρ records whether to reserve an output at w0.
Read binary addresses in reverse order. A true final bit always
requires n+1 outputs. Setting ρ constantly false gives the interior
with all outputs internal at every nonempty word.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Classical
open Paper7.TreeGame.Port (m Offset m_pos)
open scoped Paper7.TreeGame.Port
namespace Paper7.TreeGame.Covered

variable {n : ℕ}

abbrev Reservations := List Bool → Bool
def fullSlots : Reservations := fun _ => false

structure Scheme (n : ℕ) (ρ : Reservations) extends Port.Templates n

def pattern (ρ : Reservations) : List Bool → List Bool
  | [] => []
  | true::_ => [true]
  | false::w => if ρ w then [false] else [true]

def up (n : ℕ) (ρ : Reservations) (w : List Bool) := Port.up n (pattern ρ w)

variable (ρ : Reservations)

theorem slots (n : ℕ) (b : Bool) (w : List Bool) :
    up n ρ (b::w) = if b = false ∧ ρ w then n else n+1 := by
  cases b <;> cases h : ρ w <;> simp [up,pattern,Port.up,heightLabel,h]

theorem up_low (w : List Bool) (b : Bool) : n ≤ up n ρ (b::w) := by
  rw [slots]
  split <;> omega

theorem up_high (w : List Bool) : up n ρ w ≤ n+1 := Port.up_high _

def W (n : ℕ) (ρ : Reservations) : List Bool → ℝ
  | [] => 1
  | b::w => W n ρ w * m n b / up n ρ (b::w)

theorem w_pos (hn : 2 ≤ n) (w : List Bool) : 0 < W n ρ w := by
  induction w with
  | nil => simp [W]
  | cons b w ih =>
    have h := m_pos hn b
    have u := lt_of_lt_of_le (by omega : 0 < n) (up_low ρ w b)
    rw [W]
    positivity

theorem link_mass (hn : 2 ≤ n) (w : List Bool) (b : Bool) :
    (up n ρ (b::w):ℝ)*W n ρ (b::w) = (m n b:ℝ)*W n ρ w := by
  have h : 0 < (up n ρ (b::w):ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < n) (up_low ρ w b)
  rw [W,mul_div_cancel₀ _ h.ne',mul_comm]

theorem children (hn : 2 ≤ n) (w : List Bool) :
    W n ρ (false::w) + W n ρ (true::w) ≤ Port.r n * W n ρ w := by
  unfold Port.r
  rw [add_mul]
  apply add_le_add
  · have hm := link_mass ρ hn w false
    simp [m] at hm
    have le : (n:ℝ) ≤ up n ρ (false::w) := by exact_mod_cast up_low ρ w false
    have h := mul_le_mul_of_nonneg_right le (w_pos ρ hn (false::w)).le
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact h.trans_eq hm
  · have hm := link_mass ρ hn w true
    simp [slots,m,Nat.cast_sub (by omega : 1 ≤ n)] at hm
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact hm.le

theorem total (hn : 2 ≤ n) : Summable (W n ρ) :=
  Port.total_of_children hn (W n ρ) (w_pos ρ hn) rfl (children ρ hn)

abbrev Key (n : ℕ) := Port.Key n
def weight (n : ℕ) (ρ : Reservations) (k : Key n) := W n ρ k.1
abbrev Ω (n : ℕ) (ρ : Reservations) := Point (Key n) (weight n ρ)

theorem sum_weight (hn : 2 ≤ n) : Summable (weight n ρ) := by
  have h := (total ρ hn).mul_of_nonneg ((hasSum_fintype (fun _ : Offset n => (1:ℝ))).summable)
    (fun w => (w_pos ρ hn w).le) (fun _ => zero_le_one)
  unfold weight
  simpa using h

variable {ρ}
def key (x : Ω n ρ) := x.val.1
def word (x : Ω n ρ) := (key x).1
def off (x : Ω n ρ) := (key x).2
def time (x : Ω n ρ) := x.val.2

namespace Scheme
variable (P : Scheme n ρ)

def label (x : Ω n ρ) := P.s (pattern ρ (word x)) (off x)

def Link (c : Palette n) (x y : Ω n ρ) : Prop :=
  ∃ (b : Bool) (j k : ℕ), word y = b :: word x ∧ j < m n b ∧ k < up n ρ (word y) ∧
    c = (P.input b j (off x)).succ ∧ c = (P.output k (off y)).succ ∧
    time x + j * W n ρ (word x) = time y + k * W n ρ (word y)

end Scheme

end Paper7.TreeGame.Covered
