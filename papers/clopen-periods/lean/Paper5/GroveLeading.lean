import Paper5.GroveDetect

/-!
# Keeping the leading terms of a relation

Formal coefficients are defined on the whole base. On independent
edge tuples they can be recovered from a mixed finite difference.
-/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "E" => Edge Γ L
local notation "Z" => F.Stopped

variable [ContinuousConstSMul Γ X]

def lower (n : ℕ) := Forest.relations (Forest.action (Γ := Γ)) (F.deg n)

structure Mask (n : ℕ) where
  onSet : Finset E → Clopens X
  stable : ∀ g : Γ, ∀ T x, g • x ∈ onSet (move g T) ↔ x ∈ onSet T
  full : ∀ T : Finset E, T.card = n+1 → ∀ x, F.Apart T x → x ∈ onSet T

def part {n : ℕ} (Q : F.Mask n) (T : Finset E) : C(X,ℤ) →+ C(F.Stopped,ℤ) where
  toFun a := F.mono T (charFn (Q.onSet T) * a)
  map_zero' := by ext; simp [F.mono_apply]
  map_add' a b := by ext; simp [F.mono_apply,mul_add,add_mul]

def Leading (n : ℕ) (f : C(F.Stopped,ℤ)) : Prop :=
  ∃ (D : Finset (Finset E)) (A : Finset E → C(X,ℤ)),
    (∀ T ∉ D, A T = 0) ∧
    (∀ T : Finset E, T.card = n+1 → ∀ (x : X) (δ : C(F.Stopped,ℤ) →+ ℤ), F.Detect T x δ → δ f = A T x) ∧
    ∀ Q : F.Mask n, ∀ U : Finset (Finset E), D ⊆ U →
      f - ∑ T ∈ U, F.part Q T (A T) ∈ F.lower n

variable {F} {f u : C(F.Stopped,ℤ)} {n : ℕ}

theorem Leading.zero (F : Family Γ X L) (n : ℕ) : F.Leading n 0 := by
  refine ⟨∅,fun _ => 0,fun _ _ => rfl,fun _ _ _ _ _ => by simp,fun _ _ _ => ?_⟩
  simp

theorem Leading.add (h : F.Leading n f) (k : F.Leading n u) : F.Leading n (f+u) := by
  obtain ⟨D,A,ha,hb,hc⟩ := h
  obtain ⟨P,B,ba,bb,bc⟩ := k
  refine ⟨D ∪ P,fun T => A T + B T,?_,?_,?_⟩
  · intro T ht
    simp only [mem_union,not_or] at ht
    simp only [ha _ ht.1,ba _ ht.2,zero_add]
  · intro T ht x δ e
    dsimp only
    rw [map_add,hb T ht x δ e,bb T ht x δ e,add_apply]
  intro Q U hU
  simp only [map_add,sum_add_distrib]
  rw [add_sub_add_comm]
  exact (F.lower n).add_mem (hc Q U (subset_union_left.trans hU)) (bc Q U (subset_union_right.trans hU))

theorem Leading.neg (h : F.Leading n f) : F.Leading n (-f) := by
  obtain ⟨D,A,ha,hb,hc⟩ := h
  refine ⟨D,fun T => -A T,fun T ht => by simp only [ha T ht,neg_zero],?_,?_⟩
  · intro T ht x δ e
    dsimp only
    rw [map_neg,hb T ht x δ e,neg_apply]
  intro Q U hU
  simpa only [map_neg,sum_neg_distrib,neg_sub_neg,neg_sub] using (F.lower n).neg_mem (hc Q U hU)

end Paper5.Grove.Family
