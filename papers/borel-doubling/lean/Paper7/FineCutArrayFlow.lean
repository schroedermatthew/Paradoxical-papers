import Paper7.FineCutMoves

/-! # Paper 7 §§11.1 and 13.1. Heights and cutoff currents on arrays

Unlike on the rooted space, a step across an unused edge can change
the array. Each edge carries one net current, irrespective of its
arrow multiplicities. We measure it inward at the current root, so
reversing a step shifts the cutoff by the actual height change.
-/

noncomputable section
open Paper7.Threshold Function
open Paper7.Arrays.Example (Γ T Alphabet step_mul_self)
namespace Paper7.TreeGame.Fine.Array
variable {n : ℕ}

def shift (i : Palette n) (y : T n) := generator i • y

theorem twice (i : Palette n) (y : T n) : shift i (shift i y) = y := by
  rw [shift,shift,← mul_smul,generator,step_mul_self,one_smul]

theorem cont (i : Palette n) : Continuous (shift i) := continuous_const_smul _

def count (i : Palette n) (y : T n) :=
  (Finset.univ.filter fun j : Fin n => (y.val 1 j).1 = i.succ).card

theorem local_count (i : Palette n) : IsLocallyConstant (count i) := by
  have h : Continuous (fun y : T n => y.val 1) :=
    (continuous_apply 1).comp (show Continuous (fun y : T n => y.val) from continuous_subtypeVal)
  exact ((IsLocallyConstant.iff_continuous _).mpr h).comp fun u =>
    (Finset.univ.filter fun j => (u j).1 = i.succ).card

def changeAt (i : Palette n) (y : T n) : ℤ :=
  if count i y = 1 ∧ count i (shift i y) = 0 then -1
  else if count i y = 0 ∧ count i (shift i y) = 1 then 1 else 0

theorem flip (i : Palette n) (y : T n) : changeAt i (shift i y) = -changeAt i y := by
  simp only [changeAt,twice]
  split_ifs <;> omega

theorem unit (i : Palette n) (y : T n) : -1 ≤ changeAt i y ∧ changeAt i y ≤ 1 := by
  unfold changeAt
  split_ifs <;> omega

theorem measurable_changeAt (i : Palette n) : Measurable (changeAt i) := by
  have h := (local_count i).continuous.measurable
  have h' := h.comp (cont i).measurable
  unfold changeAt
  exact measurable_const.ite ((measurableSet_eq_fun h measurable_const).inter
    (measurableSet_eq_fun h' measurable_const)) (measurable_const.ite
    ((measurableSet_eq_fun h measurable_const).inter
      (measurableSet_eq_fun h' measurable_const)) measurable_const)

def height : List (Palette n) → T n → ℤ
  | [], _ => 0
  | i::w, y => changeAt i y + height w (shift i y)

def starts (w : List (Palette n)) (f : T n → ℤ) (t : ℤ) (y : T n) :=
  if height w y ≤ t then f y else 0

def ends (w : List (Palette n)) (f : T n → ℤ) (y : T n) :=
  f ((w.map generator).prod • y)

abbrev Current (n : ℕ) := ℤ → Palette n → T n → ℤ

def edge (i : Palette n) (q : ℤ → T n → ℤ) : Current n :=
  fun t c y => if i = c then q t y - q (t-changeAt i y) (shift i y) else 0

def flow : List (Palette n) → (T n → ℤ) → Current n
  | [], _ => 0
  | i::w, f => edge i (starts w (f ∘ shift i)) + flow w (f ∘ shift i)

theorem reverse_flow (w : List (Palette n)) (f : T n → ℤ) (t : ℤ) (i : Palette n) (y : T n) :
    flow w f (t-changeAt i y) i (shift i y) = -flow w f t i y := by
  induction w generalizing f with
  | nil => simp [flow]
  | cons c w ih =>
    simp only [flow,Pi.add_apply,ih,edge]
    by_cases h : c = i
    · subst c
      simp only [ite_true,flip,twice,sub_neg_eq_add,sub_add_cancel]
      ring
    · simp [h]

theorem total (w : List (Palette n)) (f : T n → ℤ) (t : ℤ) (y : T n) :
    ∑ i, flow w f t i y = (if 0 ≤ t then ends w f y else 0) - starts w f t y := by
  induction w generalizing f with
  | nil => simp [flow,starts,height,ends]; split <;> omega
  | cons i w ih =>
    have he : starts w (f ∘ shift i) (t-changeAt i y) (shift i y) = starts (i::w) f t y := by
      simp only [starts,height,comp_apply,twice]
      split_ifs <;> omega
    have h : ends (i::w) f y = ends w (f ∘ shift i) y := by
      simp only [ends,List.map_cons,List.prod_cons,mul_smul,comp_apply,shift]
    simp only [flow,Pi.add_apply,Finset.sum_add_distrib,ih,edge,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,he,h]
    ring

theorem height_le (w : List (Palette n)) (y : T n) :
    -(w.length : ℤ) ≤ height w y ∧ height w y ≤ w.length := by
  induction w generalizing y with
  | nil => simp [height]
  | cons i w ih =>
    specialize ih (shift i y)
    have := unit i y
    simp only [height,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem starts_all {w : List (Palette n)} {t : ℤ} (h : w.length ≤ t) (f : T n → ℤ) (x : T n) :
    starts w f t x = f x := ite_eq_left ((height_le w x).2.trans h)

theorem starts_none {w : List (Palette n)} {t : ℤ} (h : t < -(w.length : ℤ))
    (f : T n → ℤ) (x : T n) : starts w f t x = 0 :=
  ite_eq_right (not_le.mpr (h.trans_le (height_le w x).1))

theorem flow_low (w : List (Palette n)) (f : T n → ℤ) (t : ℤ)
    (ht : t < -(w.length : ℤ)) : flow w f t = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    funext c y
    have := unit i y
    simp only [flow,Pi.add_apply,edge,ih _ (by omega),Pi.zero_apply,
      starts_none (w := w) (t := t) (by omega),
      starts_none (w := w) (t := t-changeAt i y) (by omega)]
    simp

theorem flow_high (w : List (Palette n)) (f : T n → ℤ) (t r : ℤ)
    (ht : w.length ≤ t) (hr : w.length ≤ r) : flow w f t = flow w f r := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht hr
    funext c y
    have := unit i y
    simp only [flow,Pi.add_apply,edge,ih _ (by omega) (by omega),
      starts_all (w := w) (t := t) (by omega),
      starts_all (w := w) (t := t-changeAt i y) (by omega),
      starts_all (w := w) (t := r) (by omega),
      starts_all (w := w) (t := r-changeAt i y) (by omega)]

theorem flow_bound (w : List (Palette n)) (f : T n → ℤ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (t : ℤ) (c : Palette n) (y : T n) :
    -(w.length : ℤ) ≤ flow w f t c y ∧ flow w f t c y ≤ w.length := by
  induction w generalizing f with
  | nil => simp [flow]
  | cons i w ih =>
    specialize ih (f ∘ shift i) (fun _ => hf _)
    have bound (s : ℤ) (z : T n) :
        0 ≤ starts w (f ∘ shift i) s z ∧ starts w (f ∘ shift i) s z ≤ 1 := by
      unfold starts
      split
      · exact hf _
      · omega
    have := bound t y
    have := bound (t-changeAt i y) (shift i y)
    simp only [flow,Pi.add_apply,edge,List.length_cons,Nat.cast_add,Nat.cast_one]
    split <;> omega

theorem measurable_height (w : List (Palette n)) : Measurable (height w) := by
  induction w with
  | nil => exact measurable_const
  | cons i w ih => exact (measurable_changeAt i).add (ih.comp (cont i).measurable)

theorem measurable_flow (w : List (Palette n)) {f : T n → ℤ} (hf : Measurable f)
    (t : ℤ) (c : Palette n) : Measurable (flow w f t c) := by
  induction w generalizing f with
  | nil => exact measurable_const
  | cons i w ih =>
    have hm := (cont i).measurable
    rw [flow]
    apply Measurable.add _ (ih (hf.comp hm))
    unfold edge
    by_cases e : i = c
    · simp only [ite_eq_left e,starts]
      exact ((hf.comp hm).ite (measurableSet_le (measurable_height w) measurable_const)
        measurable_const).sub (((hf.comp hm).comp hm).ite
          (measurableSet_le ((measurable_height w).comp hm)
            (measurable_const.sub (measurable_changeAt i))) measurable_const)
    · simp only [ite_eq_right e]
      exact measurable_const

end Paper7.TreeGame.Fine.Array
