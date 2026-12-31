import Paper5.Pieces

/-!
# Actual copy labels

`Tagged` gives the two partitions of §1.1. Each sum counts the number
of pieces covering the indicated point on exactly one specified copy.
The common refinement by both endpoint numbers makes the tags constant
on each piece, including when source and target counts differ.
-/

noncomputable section
open Classical Finset
namespace Paper5
variable {V Γ : Type*} [TopologicalSpace V] [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V]
  {L R : Set V} {m n : ℕ}

def Tagged (Γ : Type*) [Group Γ] [MulAction Γ V] [ContinuousConstSMul Γ V]
    (L R : Set V) (m n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (U : J → Fin m → Fin n → Set V) (g : J → Γ),
    (∀ i a b, IsClopen (U i a b)) ∧
    (∀ x a, ∑ t : J × Fin n, stack (U t.1 a t.2) 1 x = stack L 1 x) ∧
    (∀ y b, ∑ t : J × Fin m, stack (motion (g t.1) '' U t.1 t.2 b) 1 y = stack R 1 y)

theorem Tagged.forget (h : Tagged Γ L R m n) : Moves Γ (stack L m) (stack R n) := by
  obtain ⟨J, _, U, g, hc, hl, hr⟩ := h
  refine ⟨Fin m × (J × Fin n), inferInstance, fun t => U t.2.1 t.1 t.2.2,
    fun t => g t.2.1, fun t => hc _ _ _, ?_, ?_⟩
  · intro x
    rw [Fintype.sum_prod_type]
    change ∑ a, ∑ t : J × Fin n, stack (U t.1 a t.2) 1 x = _
    simp_rw [hl]
    by_cases hx : x ∈ L <;> simp [stack, hx]
  · intro y
    rw [Fintype.sum_prod_type]
    have reorder (f : Fin m → J → Fin n → ℕ) :
        (∑ a, ∑ t : J × Fin n, f a t.1 t.2) = ∑ b, ∑ t : J × Fin m, f t.2 t.1 b := by
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
      simp_rw [show ∀ i, (∑ a, ∑ b, f a i b) = (∑ b, ∑ a, f a i b) from fun i => sum_comm]
      rw [sum_comm]
    rw [reorder (fun a i b => stack (motion (g i) '' U i a b) 1 y)]
    simp_rw [hr]
    by_cases hy : y ∈ R <;> simp [stack, hy]

theorem Moves.tagged (h : Moves Γ (stack L m) (stack R n)) : Tagged Γ L R m n := by
  obtain ⟨J, _, A, g, ha, hp, hq⟩ := h
  let e (i : J) : V ≃ₜ V := motion (g i)
  let B (i : J) := e i '' A i
  have hb (i : J) : IsClopen (B i) := clopen_move (ha i) _
  let U (i : J) (a : Fin m) (b : Fin n) := A i ∩ {x | number A i x = a.val} ∩
    (e i ⁻¹' {y | number B i y = b.val})
  have left (i : J) (x : V) (hx : x ∈ A i) : x ∈ L ∧ number A i x < m := by
    have h := (number_props A x 0).1 i hx
    rw [hp] at h
    unfold stack at h
    split at h
    · exact ⟨by assumption, h⟩
    · omega
  have right (i : J) (y : V) (hy : y ∈ B i) : y ∈ R ∧ number B i y < n := by
    have h := (number_props B y 0).1 i hy
    change number B i y < ∑ j, stack (e j '' A j) 1 y at h
    rw [hq] at h
    unfold stack at h
    split at h
    · exact ⟨by assumption, h⟩
    · omega
  refine ⟨J, inferInstance, U, g, fun i a b => ?_, ?_, ?_⟩
  · exact ((ha i).inter ((number_lc A (fun i => ha i) i).isClopen_fiber _)).inter
      (((number_lc B hb i).isClopen_fiber _).preimage (e i).continuous)
  · intro x a
    apply count_split
    · exact fun t ht => (left t.1 x ht.1.1).1
    intro hx
    have hn : a.val < ∑ i, stack (A i) 1 x := by rw [hp]; simp [stack, hx]
    obtain ⟨i, ⟨hi, he⟩, hu⟩ := (number_props A x a.val).2 hn
    let b : Fin n := ⟨_, (right i (e i x) ⟨x, hi, rfl⟩).2⟩
    refine ⟨(i, b), ⟨⟨hi, he⟩, rfl⟩, ?_⟩
    rintro ⟨j, c⟩ ⟨⟨hj, hj'⟩, hc⟩
    have hji := hu j ⟨hj, hj'⟩
    subst j
    exact Prod.ext rfl (Fin.ext (Eq.symm hc))
  · intro y b
    apply count_split
    · rintro ⟨i, a⟩ ⟨x, hx, rfl⟩
      exact (right i _ ⟨x, hx.1.1, rfl⟩).1
    intro hy
    have hn : b.val < ∑ i, stack (B i) 1 y := by
      change b.val < ∑ i, stack (e i '' A i) 1 y
      rw [hq]
      simp only [stack, ite_eq_left hy]
      exact b.isLt
    obtain ⟨i, ⟨⟨x, hx, rfl⟩, he⟩, hu⟩ := (number_props B y b.val).2 hn
    let a : Fin m := ⟨_, (left i x hx).2⟩
    refine ⟨(i, a), ⟨x, ⟨⟨hx, rfl⟩, he⟩, rfl⟩, ?_⟩
    rintro ⟨j, c⟩ ⟨z, ⟨⟨hz, hc⟩, he'⟩, heq⟩
    change e j z = e i x at heq
    change number B j (e j z) = b.val at he'
    rw [heq] at he'
    have hji := hu j ⟨⟨z, hz, heq⟩, he'⟩
    subst j
    obtain rfl := (e i).injective heq
    exact Prod.ext rfl (Fin.ext (Eq.symm hc))

/-- Clopen equidecomposability of two stacks of copies of the entire space. -/
def Equidecomp (Γ V : Type*) [Group Γ] [TopologicalSpace V] [MulAction Γ V]
    [ContinuousConstSMul Γ V] (m n : ℕ) : Prop :=
  Tagged Γ (Set.univ : Set V) Set.univ m n

def height (V : Type*) (n : ℕ) : V → ℕ := fun _ => n

omit [TopologicalSpace V] in
@[simp] theorem height_add (m n : ℕ) : height V (m+n) = height V m + height V n := rfl

omit [TopologicalSpace V] in
@[simp] theorem stack_univ (n : ℕ) : stack (Set.univ : Set V) n = height V n := by
  ext x
  simp [stack,height]

theorem equidecomp_iff : Equidecomp Γ V m n ↔ Moves Γ (height V m) (height V n) := by
  unfold Equidecomp
  rw [← stack_univ, ← stack_univ]
  exact ⟨Tagged.forget, Moves.tagged⟩

end Paper5
