import LampDimension.Residues
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.FieldSimp

/-! # §6. Restrictions to a shift orbit and the strict sufficiency argument -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension

variable {X ι : Type} [MeasurableSpace X] [Fintype ι]
    {s P : ℕ} {ε δ : ℝ}

/-- A prescribed family of local moves, with height increments. -/
def Reads (step : X → X → ℤ → Prop) (f : X → ℤ) (x : X) :=
  ∀ y r, step x y r → f y = f x + r

structure ListReads (step : X → X → ℤ → Prop) (ε : ℝ) (f : ι → X → ℤ) : Prop where
  borel : ∀ i, Measurable (f i)
  majority : ∀ x, (1-ε)*Fintype.card ι ≤ number fun i => Reads step (f i) x

/-- The qualitative second line of (1), without an a priori bound on the range. -/
def ArbitraryAccuracy (step : X → X → ℤ → Prop) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin m → X → ℤ, ListReads step δ f

variable {step : X → X → ℤ → Prop} {f : ι → X → ℤ}

theorem ListReads.onLine (h : ListReads step ε f) (b : ∀ i, InRange P (f i))
    (a : ℤ → X) (orbit : ∀ n r : ℤ, -(s:ℤ) ≤ r → r ≤ s → step (a n) (a (n+r)) r) :
    LineList s P ε (fun i => f i ∘ a) :=
  ⟨fun i x => b i (a x),fun n => (h.majority _).trans (number_mono
    fun _ e r l u => e _ _ (orbit n r l u))⟩

omit [MeasurableSpace X] in
/-- At least P−2s shifts of each successful clock read all local increments at once. -/
theorem wrap_count (p : 0 < P)
    (limited : ∀ x y k, step x y k → -(s:ℤ) ≤ k ∧ k ≤ s)
    (x : X) (f : ι → X → ℤ) :
    ((P-2*s : ℕ) : ℝ) * number (fun i => Reads step (f i) x) ≤
      number (fun ij : ι × Fin P => Reads step (fun y => residue P (f ij.1 y) ij.2) x) := by
  rw [number_sum,number_sum,Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : Reads step (f i) x
  · rw [ite_eq_left h,mul_one,← safe_count p s (f i x),← number_sum]
    apply number_mono
    intro k hk y r e
    change residue P (f i y) k = residue P (f i x) k + r
    rw [h y r e]
    exact residue_add hk (limited _ _ _ e).1 (limited _ _ _ e).2
  · rw [ite_eq_right h,mul_zero]
    exact sum_nonneg fun _ _ => by split <;> norm_num

theorem wrap (p : 0 < P)
    (limited : ∀ x y k, step x y k → -(s:ℤ) ≤ k ∧ k ≤ s)
    (h : ListReads step δ f)
    (enough : (1-ε)*(P:ℝ) ≤ (1-δ)*((P-2*s : ℕ):ℝ)) :
    ListReads step ε (fun ij : ι × Fin P => fun x => residue P (f ij.1 x) ij.2) := by
  constructor
  · intro ij
    exact (measurable_of_countable (fun u => residue P u ij.2)).comp (h.borel ij.1)
  intro x
  apply le_trans _ (wrap_count p limited x f)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)),
    mul_le_mul_of_nonneg_left (h.majority x) (Nat.cast_nonneg (α := ℝ) (P-2*s))]

/-- Theorem D, strict sufficiency from the qualitative conclusion of Theorem A. -/
theorem theoremD_sufficient (p : 0 < P) (e : ε < 1) (strict : 2*(s:ℝ) < ε*P)
    (limited : ∀ x y k, step x y k → -(s:ℤ) ≤ k ∧ k ≤ s)
    (clocks : ArbitraryAccuracy step) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : Fin m × Fin P → X → ℤ,
      (∀ i, InRange P (g i)) ∧ ListReads step ε g := by
  have pp : 0 < (P:ℝ) := by positivity
  have l : 2*s < P := by
    have a : 2*(s:ℝ) < (P:ℝ) := strict.trans (by nlinarith)
    exact_mod_cast a
  let δ := min (1/2:ℝ) ((ε*P-2*s)/P)
  have a : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr strict) pp)
  obtain ⟨m,hm,f,h⟩ := clocks δ a (min_le_left _ _)
  have b := (le_div_iff₀ pp).mp (show δ ≤ (ε*P-2*s)/P from min_le_right _ _)
  refine ⟨m,hm,_,fun i x => residue_range p i.2 (f i.1 x),wrap p limited h ?_⟩
  rw [Nat.cast_sub l.le,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith [mul_nonneg a.le (Nat.cast_nonneg (α := ℝ) s)]

end LampDimension
