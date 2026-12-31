import Paper5.TwoForestsNet

/-! # Integrating the signed moments over the base -/

noncomputable section

namespace Paper5.Arrows.Net
open Classical TopologicalSpace

variable {Γ X V C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [MulAction Γ V]
  [Finite C] (D : Net Γ X V C)

/-- Write a function as a finite linear combination of zero-cylinder
indicators with continuous integral coefficients on the base. -/
def Rep (f : C(D.Choices,ℤ)) (r : C(X,ℤ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (s : J → Finset V) (a : J → C(X,ℤ)),
    (∀ z, f z = ∑ j, if Zeros z.val.2 (s j) then a j z.val.1 else 0) ∧
    r = ∑ j, a j * D.weight (s j)

variable {D} {f h : C(D.Choices,ℤ)} {r t : C(X,ℤ)}

theorem Rep.add (hf : D.Rep f r) (hh : D.Rep h t) : D.Rep (f + h) (r + t) := by
  obtain ⟨A,_,s,a,ef,er⟩ := hf
  obtain ⟨B,_,u,b,eh,et⟩ := hh
  refine ⟨A ⊕ B, inferInstance,Sum.elim s u,Sum.elim a b,?_,?_⟩
  · intro z
    rw [add_apply,ef,eh,Fintype.sum_sum_type]
    rfl
  · rw [er,et,Fintype.sum_sum_type]
    rfl

theorem Rep.neg (hf : D.Rep f r) : D.Rep (-f) (-r) := by
  obtain ⟨A,_,s,a,ef,er⟩ := hf
  refine ⟨A, inferInstance,s,-a,?_,?_⟩
  · intro z
    rw [neg_apply,ef,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  · simp [er, neg_mul]

theorem Rep.unique (hf : D.Rep f r) (hh : D.Rep f t) : r = t := by
  have e := hf.add hh.neg
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  obtain ⟨A,_,s,a,ef,er⟩ := e
  rw [← sub_eq_zero,er]
  ext x
  rw [sum_apply]
  exact valuation (D.inj x) s (fun j => a j x) fun β hβ => (ef ⟨(x,β),hβ⟩).symm

theorem Rep.base (D : Net Γ X V C) (a : C(X,ℤ)) : D.Rep (a.comp D.proj) a := by
  refine ⟨Unit,inferInstance,fun _ => ∅,fun _ => a,?_,?_⟩
  · simp [Zeros, proj]
  · simp

theorem Rep.test (hf : D.Rep f r) (i : Forest.Key X V) :
    ∃ t, D.Rep (f * Forest.test D.proj D.bit i) t := by
  obtain ⟨A,_,s,a,ef,_⟩ := hf
  cases i with
  | inl U =>
    refine ⟨_,A,inferInstance,s,fun j => a j * charFn U,?_,rfl⟩
    intro z
    rw [mul_apply,ef,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp [Forest.test,proj]
  | inr i =>
    refine ⟨_,A,inferInstance,fun j => insert i (s j),a,?_,rfl⟩
    intro z
    rw [mul_apply,ef,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have mem : z ∈ D.bit i ↔ z.val.2 i = false := Iff.rfl
    by_cases h : z.val.2 i = false
    · have e : Zeros z.val.2 (insert i (s j)) ↔ Zeros z.val.2 (s j) := by simp [Zeros,h]
      simp only [Forest.test,charFn_apply,mem,ite_eq_left h,mul_one,e]
    · have e : ¬ Zeros z.val.2 (insert i (s j)) := fun hh => h (hh _ (Finset.mem_insert_self _ _))
      simp only [Forest.test,charFn_apply,mem,ite_eq_right h,mul_zero,ite_eq_right e]

variable (D) [CompactSpace X] [TotallySeparatedSpace X]

theorem represented (f : C(D.Choices,ℤ)) : ∃ r, D.Rep f r := by
  let H : AddSubgroup C(D.Choices,ℤ) := {
    carrier := {f | ∃ r, D.Rep f r}
    zero_mem' := ⟨0,Rep.base D 0⟩
    add_mem' := by rintro _ _ ⟨_,hp⟩ ⟨_,hq⟩; exact ⟨_,hp.add hq⟩
    neg_mem' := by rintro _ ⟨_,hp⟩; exact ⟨_,hp.neg⟩ }
  have h (n : ℕ) : Forest.stage D.proj D.bit n ≤ H := by
    induction n with
    | zero =>
      rw [Forest.stage]
      rintro _ ⟨a,rfl⟩
      exact ⟨_,Rep.base D a⟩
    | succ n ih =>
      rw [Forest.stage]
      refine sup_le ih ((AddSubgroup.closure_le _).mpr ?_)
      rintro _ ⟨f,hf,i,rfl⟩
      obtain ⟨_,he⟩ := (show ∃ a, D.Rep f a from ih hf)
      exact he.test i
  have sep (x y : D.Choices) (hp : D.proj x = D.proj y)
      (hb : ∀ i, x ∈ D.bit i ↔ y ∈ D.bit i) : x = y := by
    refine Subtype.ext (Prod.ext hp (funext fun i => ?_))
    have h' : x.val.2 i = false ↔ y.val.2 i = false := hb i
    cases ex : x.val.2 i <;> cases ey : y.val.2 i <;> simp_all only [iff_false,iff_true,not_true_eq_false,reduceCtorEq]
  obtain ⟨n,hn⟩ := Forest.exhaustive D.proj D.bit sep f
  exact h n hn

variable [ContinuousConstSMul Γ X]

omit [CompactSpace X] [TotallySeparatedSpace X] in
theorem Rep.pullback {D : Net Γ X V C} {f : C(D.Choices,ℤ)} {r : C(X,ℤ)}
    (hf : D.Rep f r) (g : Γ) : D.Rep (pull g f) (pull g r) := by
  obtain ⟨A,_,s,a,ef,er⟩ := hf
  refine ⟨A,inferInstance,fun j => (s j).image (g⁻¹ • ·),fun j => pull g (a j),?_,?_⟩
  · intro z
    rw [pull_apply,ef]
    apply Finset.sum_congr rfl
    intro j _
    have e : Zeros (g • z).val.2 (s j) ↔ Zeros z.val.2 ((s j).image (g⁻¹ • ·)) := by
      rw [Zeros,Zeros,Finset.forall_mem_image]
      rfl
    simp only [e]
    rfl
  · ext x
    simp only [er, pull_apply, sum_apply, mul_apply, D.weight_smul]

/-- The lift of a charge to the closed space of forests. -/
def lift (μ : Charge Γ X ℤ) : Charge Γ D.Choices ℤ where
  val := {
    toFun f := μ.val (D.represented f).choose
    map_zero' := by
      rw [(D.represented 0).choose_spec.unique (Rep.base D 0),map_zero]
    map_add' f h := by
      rw [(D.represented (f+h)).choose_spec.unique
        ((D.represented f).choose_spec.add (D.represented h).choose_spec), map_add] }
  unit := by
    change μ.val (D.represented 1).choose = 1
    rw [(D.represented 1).choose_spec.unique (Rep.base D 1),μ.unit]
  inv g f := by
    change μ.val (D.represented (pull g f)).choose = μ.val (D.represented f).choose
    rw [(D.represented (pull g f)).choose_spec.unique
      ((D.represented f).choose_spec.pullback g),μ.inv]

end Paper5.Arrows.Net
