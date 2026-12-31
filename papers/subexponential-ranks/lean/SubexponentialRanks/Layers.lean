import SubexponentialRanks.Tasks
import Mathlib.Order.Sum.Order
import Mathlib.Order.Prod.Lex.Basic

/-! # §5.3. Order the pieces from the stage and the first successful test -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X I : Type} [MeasurableSpace X] [LinearOrder I] {R : X → X → Prop}

/-- The stage data needed for the ordering argument in §5.3.
The predicate f at a vertex says that task i in that direction passes (2)
at its removal stage. We only need its monotonicity for edges
whose opposite endpoint has not yet been removed. -/
structure Layers (R : X → X → Prop) (I : Type) [LinearOrder I] where
  stage : X → I
  fiber : ∀ i, MeasurableSet {x | stage x = i}
  w : ℕ → X → ℕ
  cost : ∀ i, Measurable (w i)
  f : Bool → ℕ → X → Prop
  test : ∀ b i, Measurable (f b i)
  exhaust : ∀ x, ∃ b i, f b i x
  forward : ∀ x y i, R x y → stage x ≤ stage y → f true i x → stage y = stage x ∧ f true i y
  backward : ∀ x y i, R x y → stage y ≤ stage x → f false i y → stage x = stage y ∧ f false i x
  success : ∀ b i x, f b i x →
    Pass (if b then R else flip R) {y | stage x ≤ stage y} (w i) x

abbrev Key (I : Type) := (I ×ₗ ℕ) ⊕ₗ (Iᵒᵈ ×ₗ ℕᵒᵈ)

theorem layers [StandardBorelSpace X] [Countable I] [Nonempty I]
    (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) (A : Layers R I) : ∃ u, Ranks R u := by
  let p (x) := ∃ i, A.f true i x
  have b : Measurable p := Measurable.exists (A.test true)
  let good (x) (i) := if p x then A.f true i x else A.f false i x
  have ok (x) : ∃ i, good x i := by
    by_cases h : p x
    · simpa only [good,ite_eq_left h] using h
    obtain ⟨c,i,k⟩ := A.exhaust x
    cases c
    · exact ⟨i,by simpa only [good,ite_eq_right h]⟩
    exact (h ⟨i,k⟩).elim
  let j (x) := Nat.find (ok x)
  have m : Measurable j := measurable_find ok fun i =>
    (Measurable.ite b.setOf (A.test true i) (A.test false i)).setOf
  have left (x) (e : p x) : A.f true (j x) x := by
    have g : good x (j x) := Nat.find_spec (ok x)
    unfold good at g
    simp only [e,↓reduceIte] at g
    exact g
  have right (x) (e : ¬ p x) : A.f false (j x) x := by
    have g : good x (j x) := Nat.find_spec (ok x)
    unfold good at g
    simp only [e,↓reduceIte] at g
    exact g
  let key (x) : Key I := if p x then
    toLex (.inr (toLex (OrderDual.toDual (A.stage x),OrderDual.toDual (j x)))) else
    toLex (.inl (toLex (A.stage x,j x)))
  have order (x y) (e : R x y) : key x = key y ∨ key x < key y := by
    by_cases a : p x
    · have c : p y := by
        by_cases d : A.stage x ≤ A.stage y
        · exact ⟨_,(A.forward x y _ e d (left x a)).2⟩
        by_contra no
        exact d (A.backward _ _ _ e (le_of_not_ge d) (right y no)).1.le
      simp only [key,ite_eq_left a,ite_eq_left c]
      rcases lt_or_ge (A.stage y) (A.stage x) with l|l
      · exact .inr (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.lt_iff.mpr (.inl l)))
      obtain ⟨t,h⟩ := A.forward _ _ _ e l (left _ a)
      have d : j y ≤ j x := Nat.find_min' (ok y) (by simpa only [good,ite_eq_left c])
      rcases d.eq_or_lt with q|q
      · exact .inl (by rw [q,t])
      exact .inr (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.lt_iff.mpr
        (.inr ⟨congrArg OrderDual.toDual t.symm,q⟩)))
    by_cases c : p y
    · simp only [key,ite_eq_right a,ite_eq_left c]
      exact .inr (Sum.Lex.inl_lt_inr _ _)
    simp only [key,ite_eq_right a,ite_eq_right c]
    rcases lt_or_ge (A.stage x) (A.stage y) with l|l
    · exact .inr (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (.inl l)))
    obtain ⟨t,h⟩ := A.backward _ _ _ e l (right _ c)
    have d : j x ≤ j y := Nat.find_min' (ok x) (by simpa only [good,ite_eq_right a])
    rcases d.eq_or_lt with q|q
    · exact .inl (by rw [q,t])
    exact .inr (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.lt_iff.mpr (.inr ⟨t,q⟩)))
  let ct : Countable (Key I) := by
    change Countable ((I × ℕ) ⊕ (I × ℕ))
    infer_instance
  let neK : Nonempty (Key I) := ⟨toLex (.inl (toLex (Classical.arbitrary I,0)))⟩
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat (Key I)
  let label (x) := code (key x)
  let inst : MeasurableSpace I := ⊤
  have mi : Measurable A.stage := measurable_to_countable' A.fiber
  have ml : Measurable label := by
    let inst2 : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    let l (z : I × ℕ) := code (toLex (.inl (toLex z)))
    let r (z : I × ℕ) := code (toLex (.inr
      (toLex (OrderDual.toDual z.1,OrderDual.toDual z.2))))
    simp only [label,key,apply_ite code]
    exact Measurable.ite b.setOf ((measurable_of_countable r).comp (mi.prodMk m))
      ((measurable_of_countable l).comp (mi.prodMk m))
  apply tasks G F acyclic ml (Function.invFun code)
  · intro x y e
    rcases order x y e with a|a
    · exact .inl (congrArg code a)
    right
    unfold label
    rwa [Function.leftInverse_invFun inj _,Function.leftInverse_invFun inj _]
  intro n
  by_cases ne : ∃ x, label x = n
  · obtain ⟨x,hx⟩ := ne
    have eq (y) (hy : label y = n) : A.stage y = A.stage x ∧ j y = j x ∧ (p y ↔ p x) := by
      have k : key y = key x := inj (hy.trans hx.symm)
      unfold key at k
      by_cases u : p y <;> by_cases v : p x <;> simp [u,v] at k ⊢ <;> exact k
    refine ⟨{y | A.stage x ≤ A.stage y},A.w (j x),fun y hy => (eq y hy).1.ge,A.cost _,?_⟩
    by_cases c : p x
    · left
      intro y hy
      obtain ⟨t,d,g⟩ := eq y hy
      have s := A.success _ _ _ (left _ (g.mpr c))
      rw [t,d] at s
      exact s
    right
    intro y hy
    obtain ⟨t,d,g⟩ := eq y hy
    have s := A.success _ _ _ (right _ (mt g.mp c))
    rw [t,d] at s
    exact s
  exact ⟨univ,A.w 0,subset_univ _,A.cost 0,.inl fun x h => (ne ⟨x,h⟩).elim⟩

#print axioms layers

end SubexponentialRanks
