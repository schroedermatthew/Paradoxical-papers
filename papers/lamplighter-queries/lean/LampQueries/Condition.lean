import LampQueries.Shape

/-! # §§3–4. Conditioning on a hit and projecting to shape and position -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Law
variable {α : Type} [Fintype α] (p : Law α)

theorem subtype_sum (E : α → Prop) :
    ∑ j : Subtype E, p.w j.val = p.prob E := by
  unfold prob
  rw [← sum_filter]
  exact (sum_subtype _ (fun j => by simp) _).symm

def cond (E : α → Prop) (pos : 0 < p.prob E) : Law (Subtype E) where
  w i := p.w i.val / p.prob E
  pos i := div_pos (p.pos _) pos
  total := by rw [← sum_div,p.subtype_sum,div_self pos.ne']

theorem split (E A : α → Prop) (pos : 0 < p.prob E) :
    p.prob A = p.prob E * (p.cond E pos).prob (fun i => A i.val) +
      p.prob (fun i => ¬ E i ∧ A i) := by
  have term : p.prob E * (p.cond E pos).prob (fun i => A i.val) =
      ∑ i : Subtype E, if A i.val then p.w i.val else 0 := by
    unfold prob
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases a : A i.val
    · change p.prob E * _ = _
      rw [ite_eq_left a,ite_eq_left a]
      exact mul_div_cancel₀ _ pos.ne'
    · simp [a]
  rw [term]
  conv_lhs => unfold prob; rw [← Fintype.sum_subtype_add_sum_subtype E]
  congr 1
  trans ∑ i, if ¬ E i then (if A i then p.w i else 0) else 0
  · conv_rhs => rw [← sum_filter]
    exact (sum_subtype (univ.filter (fun i => ¬ E i)) (p := fun i => ¬ E i)
      (fun j => by simp) (fun i => if A i then p.w i else 0)).symm
  apply sum_congr rfl
  intro i _
  by_cases e : E i <;> simp [e]

theorem prob_le (A : α → Prop) : p.prob A ≤ 1 := by
  rw [← p.total]
  exact sum_le_sum fun i _ => by split; exacts [le_rfl,(p.pos i).le]

theorem prob_nonneg (A : α → Prop) : 0 ≤ p.prob A :=
  sum_nonneg fun i _ => by split; exacts [(p.pos i).le,le_rfl]

theorem cond_close (E A : α → Prop) (pos : 0 < p.prob E) :
    |(p.cond E pos).prob (fun i => A i.val) - p.prob A| ≤ 1 - p.prob E := by
  let q := p.cond E pos
  have b := p.split E A pos
  have a := p.prob_mono (u := fun i => ¬ E i ∧ A i) (v := fun i => ¬ E i)
    (fun i h => h.1)
  rw [p.complement] at a
  have d := q.prob_le (fun i => A i.val)
  have c := q.prob_nonneg (fun i => A i.val)
  have l := p.prob_le E
  have f := p.prob_nonneg (fun i => ¬ E i ∧ A i)
  dsimp [q] at c d
  exact abs_sub_le_iff.mpr ⟨by nlinarith,by nlinarith⟩

/-- The variation estimate delivered by Lemma 4 on nonempty sets. -/
def spectral (n : ℕ) (D : α → Sample) :=
  ∀ j : ℕ, j < n → ∀ r : ℕ, r < n → ∀ A : Sample → Prop,
    p.prob (fun i => A (D i)) ≤ p.prob (fun i => A (push (lampMove j r) (D i))) + 0.236

variable {p} {D : α → Sample} {n : ℕ}

theorem spectral.project (h : p.spectral n D) :
    p.Near n (fun i => shape (D i)) (fun i => anchor (D i)) := by
  intro j hj r hr A
  have a := h j hj r hr (fun T => A (shape T) (anchor T))
  have z : (lampMove j r).height = 0 := rfl
  simp only [shape_push _ z,anchor_push _ z] at a
  linarith

theorem spectral.condition (h : p.spectral n D) (E : α → Prop) (pos : 0 < p.prob E)
    (big : 1-1/250 ≤ p.prob E) :
    (p.cond E pos).Near n (fun i => shape (D i.val)) (fun i => anchor (D i.val)) := by
  intro j hj r hr A
  have a := h j hj r hr (fun T => A (shape T) (anchor T))
  have z : (lampMove j r).height = 0 := rfl
  simp only [shape_push _ z,anchor_push _ z] at a
  have b := (abs_sub_le_iff.mp (p.cond_close E (fun i => A (shape (D i)) (anchor (D i))) pos)).1
  have c := (abs_sub_le_iff.mp (p.cond_close E (fun i => A (shape (D i))
    (lampMove j r * anchor (D i))) pos)).2
  linarith

end LampQueries.Law
