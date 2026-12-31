import LampDimension.Horizontal
import LampDimension.Color

/-! # §4.3. Borel choices and a maximal separated set for horizontal boxes -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli

variable {X : Type} [MeasurableSpace X]

theorem first (A : ℕ → X → Prop) (b : ∀ i, Measurable (A i))
    (ex : ∀ x, ∃ i, A i x) :
    ∃ n : X → ℕ, Measurable n ∧ ∀ x, A (n x) x ∧ ∀ j, A j x → n x ≤ j :=
  ⟨fun x => Nat.find (ex x),Measurable.find (f := fun i _ => i)
    (p := A) (fun _ => measurable_const) (fun i => (b i).setOf) ex,
    fun x => ⟨Nat.find_spec (ex x),fun _ => Nat.find_min' (ex x)⟩⟩

theorem vary {Y I : Type} [MeasurableSpace Y] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] {i : X → I} (a : Measurable i)
    {f : I → X → Y} (b : ∀ n, Measurable (f n)) : Measurable fun x => f (i x) x :=
  (measurable_from_prod_countable_right (f := fun z : I × X => f z.1 z.2) b).comp
    (a.prodMk measurable_id)

variable [MulAction W X] [MeasurableConstSMul W X]

theorem choose_near (S : Finset W) {D : Set X} (b : MeasurableSet D) :
    ∃ f : X → X, Measurable f ∧ ∀ x, (∃ g ∈ S, g • x ∈ D) →
      f x ∈ D ∧ ∃ g ∈ S, g • x = f x := by
  obtain ⟨e,onto⟩ := exists_surjective_nat W
  let ok (n) (x : X) := e n ∈ S ∧ e n • x ∈ D
  let A (n : ℕ) (x : X) := ok n x ∨ ¬ ∃ i, ok i x
  have m (n) : Measurable (ok n) :=
    measurable_const.and (b.mem.comp (measurable_const_smul (e n)))
  have a (n) : Measurable (A n) := (m n).or (Measurable.exists m).not
  have ex (x) : ∃ n, A n x := by
    rcases em (∃ i, ok i x) with ⟨i,h⟩|h
    · exact ⟨i,Or.inl h⟩
    exact ⟨0,Or.inr h⟩
  obtain ⟨n,t,h⟩ := first A a ex
  refine ⟨fun x => e (n x) • x,vary t (f := fun i x => e i • x)
    (fun _ => measurable_const_smul _),?_⟩
  rintro x ⟨g,hg,hd⟩
  obtain ⟨i,rfl⟩ := onto g
  have v := (h x).1.resolve_right (not_not.mpr ⟨i,hg,hd⟩)
  exact ⟨v.2,_,v.1,rfl⟩

variable [StandardBorelSpace X]

theorem markers (m r : ℕ) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ x, ∃ g ∈ box m r, g • x ∈ D) ∧
      ∀ x ∈ D, ∀ y ∈ D, Near m r x y → x = y := by
  obtain ⟨k,c,b,proper⟩ := MajorityClock.finiteColor (X := X) (box m r)
  let far (D : Set X) (x : X) := ∀ g ∈ box m r, g • x ∉ D
  let D : ℕ → Set X := Nat.rec (motive := fun _ => Set X) ∅
    (fun i A => A ∪ {x | (c x).val = i ∧ far A x})
  have step (n) : D (n+1) = D n ∪ {x | (c x).val = n ∧ far (D n) x} := rfl
  have inc : Monotone D := monotone_nat_of_le_succ fun n => by rw [step];exact Set.subset_union_left
  have good (n) : MeasurableSet (D n) ∧
      ∀ x ∈ D n, ∀ y ∈ D n, Near m r x y → x = y := by
    induction n with
    | zero => exact ⟨MeasurableSet.empty,fun _ h => False.elim h⟩
    | succ n ih =>
      rw [step]
      have test : Measurable (fun x => (c x).val = n) :=
        (measurable_of_countable (fun i : Fin k => i.val = n)).comp b
      refine ⟨ih.1.union (test.and (Measurable.forall fun g : W =>
        measurable_const.imp (ih.1.mem.comp (measurable_const_smul g)).not)).setOf,?_⟩
      rintro x hx y hy ⟨g,hg,rfl⟩
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact ih.2 x hx _ hy ⟨_,hg,rfl⟩
      · exact (hy.2 _ (inv hg) (by rwa [inv_smul_smul])).elim
      · exact (hx.2 _ hg hy).elim
      simpa using proper x 1 (one _ _) g hg (by
        rw [one_smul];exact Fin.ext (hx.1.trans hy.1.symm))
  refine ⟨D k,(good k).1,fun x => ?_,(good k).2⟩
  rcases em (far (D (c x).val) x) with a|a
  · exact ⟨1,one _ _,by rw [one_smul];exact inc (c x).isLt (Or.inr ⟨rfl,a⟩)⟩
  unfold far at a
  push Not at a
  obtain ⟨g,hg,hy⟩ := a
  exact ⟨g,hg,inc (c x).isLt.le hy⟩

end LampDimension.Horizontal
