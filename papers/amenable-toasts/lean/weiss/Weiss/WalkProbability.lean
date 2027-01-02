import Weiss.Walk
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A path count independent of the length of a row

At any reward site there are at most H eligible slots. Independence is
needed only between different slots, so for the count we give each slot
an entire random table, with arbitrary dependence inside the table. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

namespace Walk

section FiniteChance
variable {α β : Type*} [Fintype α] [Nonempty α]

/-- The frequency of a predicate on a nonempty finite space. -/
def freq (p : α → Prop) : ℝ :=
  (∑ a, FOne.ind (p a)) / (Fintype.card α : ℝ)

theorem freq_raw (p : α → Prop) :
    ∑ a, FOne.ind (p a) = freq p * (Fintype.card α : ℝ) :=
  (div_mul_cancel₀ _ (by positivity)).symm

omit [Nonempty α] in
theorem freq_false : freq (fun _ : α => False) = 0 := by simp [freq,FOne.ind]

theorem freq_le_one (p : α → Prop) : freq p ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card α : ℝ))).mpr
  calc
    _ ≤ ∑ _a : α, (1 : ℝ) := sum_le_sum fun i _ => by
      unfold FOne.ind; split <;> norm_num
    _ = _ := by simp

theorem freq_union {p q : α → Prop} :
    freq (fun a => p a ∨ q a) ≤ freq p + freq q := by
  simp only [freq,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun a _ => by
    by_cases hp : p a <;> by_cases hq : q a <;> simp [FOne.ind,hp,hq]

theorem freq_any {ι : Type*} (s : Finset ι) (p : ι → α → Prop)
    {c : ℝ} (h : ∀ i ∈ s, freq (p i) ≤ c) :
    freq (fun a => ∃ i ∈ s, p i a) ≤ (s.card : ℝ) * c := by
  induction s using Finset.induction_on with
  | empty => simp [freq_false]
  | @insert i s hi ih =>
    have h1 := h i (mem_insert_self i s)
    have h2 := ih fun j hj => h j (mem_insert_of_mem hj)
    have e : (fun a => ∃ j ∈ insert i s, p j a) = fun a => p i a ∨ ∃ j ∈ s, p j a := by
      funext a; simp
    rw [e,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact freq_union.trans ((add_le_add h1 h2).trans_eq (by ring))

theorem freq_le {p q : α → Prop} (h : ∀ a, p a → q a) : freq p ≤ freq q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  by_cases hp : p a
  · simp [FOne.ind,hp,h a hp]
  by_cases hq : q a <;> simp [FOne.ind,hp,hq]

omit [Nonempty α] in
theorem freq_eq [Fintype β] (e : α ≃ β) (p : α → Prop) (q : β → Prop)
    (h : ∀ a, p a ↔ q (e a)) : freq p = freq q := by
  unfold freq
  rw [Fintype.card_congr e]
  exact congrArg (· / (Fintype.card β : ℝ)) (Fintype.sum_equiv e _ _ fun a => by rw [h])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def exchange (j : ι) (t : (ι → α) × α) : (ι → α) × α :=
  (Function.update t.1 j t.2,t.1 j)

omit [Fintype α] [Nonempty α] [Fintype ι] in
private theorem exchange_inv (j : ι) : Function.Involutive (exchange (α:=α) j) := by
  rintro ⟨u,a⟩; simp [exchange]

/-- Independence of the j-th entry from any event unchanged by editing it. -/
theorem independent (j : ι) (p : α → Prop) (q : (ι → α) → Prop)
    (h : ∀ u a, q (Function.update u j a) ↔ q u) :
    freq (fun u => p (u j) ∧ q u) = freq p * freq q := by
  let V := ι → α
  let a : V × α → ℝ := fun r => FOne.ind (p (r.1 j) ∧ q r.1)
  let b : V × α → ℝ := fun r => FOne.ind (q r.1) * FOne.ind (p r.2)
  have he : ∑ r, a r = ∑ r, b r := by
    refine Fintype.sum_equiv (exchange_inv (α:=α) j).toPerm _ _ ?_
    rintro ⟨u,x⟩
    change FOne.ind (p (u j) ∧ q u) =
      FOne.ind (q (Function.update u j x)) * FOne.ind (p (u j))
    rw [h]
    by_cases hp : p (u j) <;> by_cases hq : q u <;> simp [FOne.ind,hp,hq]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  dsimp only [a,b,V] at he
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul] at he
  have ha : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hV : (Fintype.card (ι → α) : ℝ) ≠ 0 := by positivity
  unfold freq
  field_simp
  linarith

end FiniteChance

section WalkCount

variable {G X α : Type*} [Group G] [MulAction G X]
    [Fintype α] [Nonempty α] {Q H : ℕ}

/-- Slot j reads only the j-th random variable. The table can contain
an arbitrary finite collection of coordinates indexed by sites. -/
def test (ok : X → ℕ → Prop) (p : X → ℕ → α → Prop) (σ : Fin Q → α)
    (x : X) (j : ℕ) : Prop := ok x j ∧ ∃ h : j < Q, p x j (σ ⟨j,h⟩)

omit [Fintype α] [Nonempty α] in
theorem test_iff (ok : X → ℕ → Prop) (p : X → ℕ → α → Prop) (σ : Fin Q → α)
    (x : X) {j : ℕ} (hj : j < Q) :
    test ok p σ x j ↔ ok x j ∧ p x j (σ ⟨j,hj⟩) :=
  and_congr_right fun _ => ⟨fun ⟨_,hp⟩ => hp, fun hp => ⟨hj,hp⟩⟩

omit [Fintype α] [Nonempty α] in
private theorem earlier_indep (S : Finset G)
    (ok : X → ℕ → Prop) (p : X → ℕ → α → Prop)
    (x : X) (j : Fin Q) (d k : ℕ) (σ : Fin Q → α) (a : α) :
    walk S (test ok p (Function.update σ j a)) d x j.val k ↔
    walk S (test ok p σ) d x j.val k := by
  apply congr_hit
  intro y i hi
  have hi' := hi.trans j.isLt
  have hne : (⟨i,hi'⟩ : Fin Q) ≠ j := fun he => hi.ne (congrArg Fin.val he)
  rw [test_iff _ _ _ _ hi',test_iff _ _ _ _ hi',Function.update_of_ne hne]

theorem prob (S : Finset G) (ok : X → ℕ → Prop) (p : X → ℕ → α → Prop)
    (hok : ∀ x, ((range Q).filter (ok x)).card ≤ H)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ x j, j < Q → freq (p x j) ≤ ε)
    (d k s : ℕ) (hs : s ≤ Q) (x : X) :
    freq (fun σ : Fin Q → α => walk S (test ok p σ) d x s k) ≤
      ((S.card : ℝ) + H) ^ d * ε ^ k := by
  induction d generalizing x s k with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simpa only [pow_zero, mul_one] using
        (freq_le_one (fun σ : Fin Q → α => walk S (test ok p σ) 0 x s 0))
    · simp only [walk, hk, freq_false]
      positivity
  | succ d ih =>
    let C := ((S.card : ℝ) + H) ^ d * ε ^ k
    have hstep : freq (fun σ : Fin Q → α =>
        ∃ g ∈ S, walk S (test ok p σ) d (g • x) s k) ≤ S.card * C :=
      freq_any S _ (fun g _ => ih _ _ hs _)
    have hclaim : freq (fun σ : Fin Q → α =>
        0 < k ∧ ∃ j < s, test ok p σ x j ∧ walk S (test ok p σ) d x j (k-1)) ≤ H * C := by
      let U := (range s).filter (ok x)
      have hu : U.card ≤ H :=
        le_trans (card_le_card (filter_subset_filter _ (range_mono hs))) (hok x)
      let q (j : ℕ) (σ : Fin Q → α) :=
        0 < k ∧ test ok p σ x j ∧ walk S (test ok p σ) d x j (k-1)
      refine (freq_le (q:=fun σ => ∃ j ∈ U, q j σ) ?_).trans ?_
      · rintro σ ⟨hk,j,hj,hx,hw⟩
        exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hx.1⟩,hk,hx,hw⟩
      have hC : 0 ≤ C := by unfold C; positivity
      refine (freq_any U q ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hC)
      intro j hj
      by_cases hk : 0 < k
      · have hj' := (mem_range.mp (mem_filter.mp hj).1).trans_le hs
        let t : Fin Q := ⟨j,hj'⟩
        let prev (σ : Fin Q → α) := walk S (test ok p σ) d x j (k-1)
        refine (freq_le (q:=fun σ => p x j (σ t) ∧ prev σ) ?_).trans ?_
        · exact fun σ he => ⟨((test_iff ok p σ x hj').mp he.2.1).2,he.2.2⟩
        rw [independent t _ prev (earlier_indep S ok p x t d (k-1))]
        have hprev : 0 ≤ freq prev := by
          unfold freq
          apply div_nonneg _ (by positivity)
          exact sum_nonneg fun i _ => by unfold FOne.ind; split <;> norm_num
        refine (mul_le_mul (hp x j hj') (ih (k-1) j hj'.le x) hprev hε).trans_eq ?_
        unfold C
        conv_rhs => rw [show ε^k = ε^(k-1) * ε by rw [← pow_succ]; congr 1; omega]
        ring
      · have hq : q j = fun _ => False := by funext σ; simp [q,hk]
        rw [hq, freq_false]; exact hC
    simp only [walk]
    refine freq_union.trans ((add_le_add hstep hclaim).trans_eq ?_)
    rw [← add_mul,pow_succ']
    unfold C; ring

end WalkCount
end Walk
end Weiss
