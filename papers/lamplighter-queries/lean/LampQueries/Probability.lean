import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! # §3. Finite laws, collision masses and the conditional chain rule -/
open Finset
open scoped Classical
noncomputable section

namespace LampQueries

variable {α β γ : Type} [Fintype α]

/-- Finite probability space restricted to its positive support. Labels on
the support need not be distinct. -/
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

namespace Law
variable (p : Law α)

def avg (f : α → ℝ) := ∑ i, p.w i * f i

theorem avg_const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg,← sum_mul,p.total,one_mul]

theorem avg_add (f g : α → ℝ) : p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : α → ℝ) : p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_scale (a : ℝ) (f : α → ℝ) : p.avg (fun i => a * f i) = a * p.avg f := by
  simp only [avg,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    p.avg (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, p.avg (f k) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]

theorem mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i).le

def prob (u : α → Prop) := ∑ i, if u i then p.w i else 0

theorem avg_event (u : α → Prop) : p.avg (fun i => if u i then 1 else 0) = p.prob u := by
  simp [avg,prob,mul_ite]

theorem complement (u : α → Prop) : p.prob (fun i => ¬ u i) = 1 - p.prob u := by
  rw [eq_sub_iff_add_eq,← p.total]
  unfold prob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : u i <;> simp [h]

theorem prob_mono {u v : α → Prop} (h : ∀ i, u i → v i) : p.prob u ≤ p.prob v := by
  refine sum_le_sum fun i _ => ?_
  by_cases a : u i
  · simp [a,h i a]
  · by_cases b : v i <;> simp [a,b,(p.pos i).le]

def mass (X : α → β) (x : β) := p.prob (fun i => X i = x)

theorem mass_pos (X : α → β) (i : α) : 0 < p.mass X (X i) := by
  refine lt_of_lt_of_le (p.pos i) ?_
  unfold mass prob
  have h := single_le_sum (f := fun j => if X j = X i then p.w j else 0)
    (fun j _ => by split; exacts [(p.pos j).le,le_rfl]) (mem_univ i)
  simpa using h

theorem mass_refine (X : α → β) (Y : α → γ)
    (h : ∀ i j, X i = X j → Y i = Y j) (i : α) :
    p.mass X (X i) ≤ p.mass Y (Y i) := p.prob_mono fun _ e => h _ _ e

theorem mass_congr (X : α → β) (Y : α → γ)
    (h : ∀ i j, X i = X j ↔ Y i = Y j) (i : α) :
    p.mass X (X i) = p.mass Y (Y i) :=
  le_antisymm (p.mass_refine X Y (fun a b => (h a b).mp) i)
    (p.mass_refine Y X (fun a b => (h a b).mpr) i)

/-- Information in X beyond a coarser observation Y, averaged over atoms. -/
def gain (X : α → β) (Y : α → γ) :=
  p.avg fun i => Real.log (p.mass Y (Y i)) - Real.log (p.mass X (X i))

theorem chain {δ : Type} (X : α → β) (Y : α → γ) (Z : α → δ) :
    p.gain X Z = p.gain X Y + p.gain Y Z := by
  unfold gain
  rw [← p.avg_add]
  congr 1
  funext i
  ring

theorem gain_nonneg (X : α → β) (Y : α → γ)
    (h : ∀ i j, X i = X j → Y i = Y j) : 0 ≤ p.gain X Y := by
  rw [← p.avg_const 0]
  exact p.mono fun i => sub_nonneg.mpr (Real.log_le_log
    (p.mass_pos X i) (p.mass_refine X Y h i))

end Law
end LampQueries
