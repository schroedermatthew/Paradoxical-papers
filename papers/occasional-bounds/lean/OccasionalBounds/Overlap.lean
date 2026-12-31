import OccasionalBounds.Increasing

/-! # §2, condition 2. A Borel local bound from countably many overlap tests -/

noncomputable section
open Set Filter
open scoped Classical
namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- At each point one bound has to work for every finite subset of the class. -/
def FiniteSubsets (E : Setoid X) : Prop :=
  ∃ P : ℕ → Part X, (∀ t x y, (P t).r x y → E.r x y) ∧
    ∀ x, ∃ q : ℕ, 0 < q ∧ ∀ A : Set X, A.Finite → A ⊆ {y | E.r x y} →
      ∀ᶠ t in atTop, Few (P t) q A

/-- Testing a fixed ball amounts to testing tuples of addresses. -/
theorem measurable_overlap (D : Listing E) (W : Windows E) (r : ℕ) (P : Part X) (q : ℕ) :
    Measurable fun x => Few P q (W.W r x) := by
  have e : (fun x => Few P q (W.W r x)) = fun x =>
      ∀ a : Fin (q+1) → ℕ, (∀ i, D.atIndex x (a i) ∈ W.W r x) →
        ∃ i j, i ≠ j ∧ P.r (D.atIndex x (a i)) (D.atIndex x (a j)) := by
    funext x
    apply propext
    constructor
    · exact fun h a => h (fun i => D.atIndex x (a i))
    · intro h z hz
      choose a ha using fun i => D.locate (W.sub _ _ _ (hz i))
      obtain ⟨i,j,d,e⟩ := h a (fun i => by rw [ha]; exact hz i)
      exact ⟨i,j,d,by rwa [ha,ha] at e⟩
  rw [e]
  exact Measurable.forall fun a =>
    (Measurable.forall fun i => (W.borel r).comp (measurable_id.prodMk (D.borel (a i)))).imp
    (Measurable.exists fun i => Measurable.exists fun j => measurable_const.and
      (P.test.comp ((D.borel (a i)).prodMk (D.borel (a j)))))

/-- Choose the least local q. The same value works for every radius. -/
theorem bound_overlap (D : Listing E) (W : Windows E) (P : ℕ → ℕ → Part X)
    (h : ∀ x, ∃ q : ℕ, 0 < q ∧ ∀ r, ∀ᶠ t in atTop, Few (P r t) q (W.W r x)) :
    ∃ q : X → ℕ, Measurable q ∧ ∀ x r, ∀ᶠ t in atTop, Few (P r t) (q x) (W.W r x) := by
  refine ⟨fun x => Nat.find (h x),measurable_find h (fun i => ?_),fun x => (Nat.find_spec (h x)).2⟩
  simp only [eventually_atTop]
  exact (measurable_const.and (Measurable.forall fun r => Measurable.exists fun k =>
    Measurable.forall fun t => measurable_const.imp (measurable_overlap D W r (P r t) i))).setOf

/-- §3, finite subsets. The positive-radius balls suffice for selecting the
bound since every finite subset occurs in a sufficiently large one. -/
theorem finite_product [StandardBorelSpace X] (D : Listing E) (h : FiniteSubsets E) :
    ProductConclusion E := by
  obtain ⟨P,sub,cover⟩ := h
  obtain ⟨q,mq,bound⟩ := bound_overlap D D.geometry.positive (fun _ => P) (fun x => by
    obtain ⟨q,pos,ok⟩ := cover x
    exact ⟨q,pos,fun r => ok _ (D.geometry.positive.finite r x) (fun y => D.geometry.positive.sub r x y)⟩)
  suffices Nonempty (Method E) from this.some.product D
  refine ⟨⟨D.geometry.positive,q,mq,fun _ _ => True,trivial,?_⟩⟩
  intro n S _ R
  let M : Menu E n := ⟨fun _ => P,fun _ => sub,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  refine ⟨M,trivial,?_⟩
  intro x v
  let A := candidates R D.geometry.positive x v
  let : Finite A := (candidates_finite R D.geometry.positive x v).to_subtype
  have inc : ∀ᶠ r in atTop, ∀ a : A, a.val ∈ D.geometry.positive.W r x :=
    eventually_all.mpr fun a => D.geometry.positive.large x _ (candidates_sub R D.geometry.positive x v a.prop)
  obtain ⟨r,hr⟩ := inc.exists
  exact (bound x r).mono fun _ hg => hg.subset (fun a ha => hr ⟨a,ha⟩)

end OccasionalBounds
