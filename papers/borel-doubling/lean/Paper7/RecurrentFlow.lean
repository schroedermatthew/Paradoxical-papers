import Paper7.Recurrent

/-! # Paper 7, §6.4. Transport on signed generators

At the same absolute cutoff, a slot leaving the root and the
reversed slot at its neighbor have opposite charges.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n : ℕ}

def moveTo (a : Slot) (x : Z n) := (edge a)⁻¹ • x

theorem continuous_moveTo (a : Slot) : Continuous (moveTo (n := n) a) :=
  continuous_const_smul _

@[simp] theorem return_move (a : Slot) (x : Z n) : moveTo (rev a) (moveTo a x) = x := by
  simp [moveTo,edge_rev]

def rise (a : Slot) (x : Z n) := delta x 1 a

theorem height_edge (a : Slot) (x : Z n) : heightAt x (edge a) = rise a x := by
  simpa [rise] using height_step x 1 a

@[simp] theorem rise_rev (a : Slot) (x : Z n) :
    rise (rev a) (moveTo a x) = -rise a x := by
  have e : delta (moveTo a x) 1 (rev a) = delta x (1 * edge a) (rev a) := by
    simp only [delta,moveTo,shift,inv_inv,mul_one,one_mul]
  exact e.trans (delta_reverse x 1 a)

theorem cont_rise (a : Slot) : Continuous (rise (n := n) a) := by
  let i := level n a
  let f := fun s : Star => if a ∈ s.out then ((plan n i).height : ℤ)
    else if rev a ∈ s.inc then -(↑(plan n i).height : ℤ) else 0
  exact (continuous_of_discreteTopology (f := f)).comp
    ((continuous_apply (1,i)).comp (continuous_subtypeVal (p := fun x => x ∈ Limit n (plan n))))

namespace Walk

def budget (n : ℕ) : Word → ℕ
  | [] => 0
  | a::w => (plan n (level n a)).height + budget n w

def height : Word → Z n → ℤ
  | [],_ => 0
  | a::w,x => rise a x + height w (moveTo a x)

theorem cont_height (w : Word) : Continuous (height (n := n) w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact (cont_rise a).add (ih.comp (continuous_moveTo _))

theorem bounds (w : Word) (x : Z n) : |height w x| ≤ (budget n w : ℤ) := by
  induction w generalizing x with
  | nil => simp [height,budget]
  | cons a w ih =>
    have h := delta_bound x 1 a
    have k := ih (moveTo a x)
    simp only [height,budget,rise,abs_le,Nat.cast_add] at h k ⊢
    omega

def push (a : Slot) (f : Z n → ℤ) := f ∘ moveTo (rev a)

def base (w : Word) (f : Z n → ℤ) (t : ℤ) (x : Z n) :=
  if height w x ≤ t then f x else 0

def dest : Word → (Z n → ℤ) → Z n → ℤ
  | [], f => f
  | a::w,f => dest w (push a f)

theorem dest_at (w : Word) (f : Z n → ℤ) (x : Z n) :
    dest w f x = f (FreeGroup.mk w • x) := by
  induction w generalizing f with
  | nil => simp [dest,← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [dest,ih]
    simp only [push,comp_apply,moveTo,edge_rev,inv_inv,
      show FreeGroup.mk (a::w) = edge a * FreeGroup.mk w from rfl,mul_smul]

def field : Word → (Z n → ℤ) → Slot → ℤ → Z n → ℤ
  | [],_,_,_,_ => 0
  | a::w,f,c,t,x =>
    (if c = a then base (a::w) f t x else 0) -
    (if c = rev a then base w (push a f) t x else 0) +
    field w (push a f) c t x


theorem base_move (a : Slot) (w : Word) (f : Z n → ℤ) (t : ℤ) (x : Z n) :
    base w (push a f) (t - rise a x) (moveTo a x) = base (a::w) f t x := by
  simp only [base,push,comp_apply,return_move,height]
  split_ifs <;> omega

theorem reverse (w : Word) (f : Z n → ℤ) (c : Slot) (t : ℤ) (x : Z n) :
    field w f (rev c) (t - rise c x) (moveTo c x) = -field w f c t x := by
  induction w generalizing f with
  | nil => simp [field]
  | cons a w ih =>
    rw [field,field,ih]
    have d : rev c ≠ c := by rcases c with ⟨v,_|_⟩ <;> simp [rev]
    by_cases e : a = c
    · subst a
      simp only [d,Ne.symm d,ite_true,ite_false,base_move]
      omega
    by_cases h : a = rev c
    · subst a
      have u := base_move (rev c) w f (t - rise c x) (moveTo c x)
      rw [return_move,rise_rev,sub_neg_eq_add,sub_add_cancel] at u
      simp only [rev_rev,d,Ne.symm d,ite_true,ite_false,← u]
      omega
    have k : c ≠ rev a := by
      intro l
      exact h (by rw [l,rev_rev])
    simp only [Ne.symm h,rev_invol.injective.eq_iff,Ne.symm e,k,ite_false]
    omega

def Covers (s : Finset Slot) (w : Word) := ∀ a ∈ w, a ∈ s ∧ rev a ∈ s

theorem balance (w : Word) (f : Z n → ℤ) (s : Finset Slot)
    (h : Covers s w) (t : ℤ) (x : Z n) :
    (∑ a ∈ s, field w f a t x) =
      base w f t x - (if 0 ≤ t then dest w f x else 0) := by
  induction w generalizing f with
  | nil => simp [field,base,dest,height]; omega
  | cons a w ih =>
    obtain ⟨ha,hr⟩ := h a (by simp)
    simp only [field,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      ha,hr,ite_true,dest]
    rw [ih _ (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    omega

end Walk
end Paper7.Recurrent
