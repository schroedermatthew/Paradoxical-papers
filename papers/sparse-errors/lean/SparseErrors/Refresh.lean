import SparseErrors.Values

/-! # §2. Independent finite experiments, including unused slots -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Experiment
variable {P W I J : Type} [Fintype W] [Fintype P]

/-- Exchanging a fresh label with the corresponding part of a uniform sample
does not change the total. This does not use an infinite product measure. -/
theorem refresh (get : W → P) (put : W → P → W)
    (read : ∀ w p, get (put w p) = p)
    (undo : ∀ w p, put (put w p) (get w) = w) (f : W → ℝ) :
    ∑ p, ∑ w, f (put w p) = Fintype.card P * ∑ w, f w := by
  let t (z : P × W) := (get z.2, put z.2 z.1)
  have it : Function.Involutive t := fun z => Prod.ext (read _ _) (undo _ _)
  let e : P × W ≃ P × W := ⟨t,t,it,it⟩
  have h := Fintype.sum_equiv e (fun z => f (put z.2 z.1)) (fun z => f z.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

def mean (f : W → ℝ) := (∑ w, f w) / Fintype.card W

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_nonneg (p) : 0 ≤ bit p := by unfold bit; split <;> simp

theorem mean_bit (p : W → Prop) [DecidablePred p] :
    mean (fun w => bit (p w)) = ((Finset.univ.filter p).card : ℝ) / Fintype.card W := by
  unfold mean
  congr 1
  have e : (fun w => bit (p w)) = fun w => if p w then (1 : ℝ) else 0 := by
    funext w
    by_cases h : p w <;> simp [bit,h]
  rw [e,← Finset.sum_filter]
  simp

theorem mean_equiv (e : W ≃ P) (f : P → ℝ) : mean (fun w => f (e w)) = mean f := by
  unfold mean
  rw [Fintype.card_congr e,Fintype.sum_equiv e _ f (fun _ => rfl)]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty P]

/-- Independent labels restricted to any embedded set of coordinates have
exactly the same law as labels generated on those coordinates alone. -/
theorem restrict (i : I → J) (inj : Function.Injective i) (f : (I → P) → ℝ) :
    mean (fun w : J → P => f (fun a => w (i a))) = mean f := by
  let get (w : J → P) := fun a => w (i a)
  let put (w : J → P) (p : I → P) := fun j => if e : ∃ a, i a = j then p e.choose else w j
  have read (w p) : get (put w p) = p := by
    funext a
    have h : ∃ b, i b = i a := ⟨a,rfl⟩
    simp only [get,put,dite_eq_left h,inj h.choose_spec]
  have undo (w p) : put (put w p) (get w) = w := by
    funext j
    by_cases h : ∃ a, i a = j
    · simp only [put,get,dite_eq_left h,h.choose_spec]
    simp only [put,dite_eq_right h]
  have eq := refresh get put read undo (fun w => f (get w))
  simp only [read,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at eq
  unfold mean
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),mul_comm,mul_comm (∑ a, f a)]
  exact eq.symm

end Experiment
end SparseErrors
