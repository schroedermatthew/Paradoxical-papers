import SparseErrors.Keys
import SparseErrors.Probability

/-! # §3. First keys, Borel tests and the independent finite priority experiment -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Priority

/-- Search a countable list for a witness to a Borel predicate. -/
theorem first {Y Z : Type} [MeasurableSpace Y] [Countable Z] (w : Z → X → Y)
    (mw : ∀ z, Measurable (w z)) (ok : Z → X → Prop) (b : ∀ z, Measurable (ok z))
    (ex : ∀ x, ∃ z, ok z x) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, ∃ z, ok z x ∧ f x = w z x := by
  rcases isEmpty_or_nonempty X with empty|inh
  · exact ⟨isEmptyElim,measurable_of_countable _,fun x => isEmptyElim x⟩
  let x := Classical.choice inh
  let : Nonempty Z := ⟨(ex x).choose⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat Z
  have a (y) : ∃ i, ok (e i) y := by
    obtain ⟨z,hz⟩ := ex y
    obtain ⟨i,rfl⟩ := onto z
    exact ⟨i,hz⟩
  exact ⟨_,Measurable.find (f := fun i => w (e i)) (p := fun i => ok (e i))
    (fun _ => mw _) (fun i => (b (e i)).setOf) a,fun y => ⟨_,Nat.find_spec (a y),rfl⟩⟩

variable [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- A canonical Borel representative in each old class. -/
theorem representatives {D : Finset G} (r : Approximation X D) :
    ∃ f : X → X, Measurable f ∧ (∀ x, r.rel x (f x)) ∧
      ∀ x y, r.rel x y → f x = f y := by
  obtain ⟨e,me⟩ := MeasureTheory.exists_measurableEmbedding_real X
  let ok := fun g : ↥D => fun x : X => r.rel x (g.val • x) ∧
    ∀ a : ↥D, r.rel x (a.val • x) → e (g.val • x) ≤ e (a.val • x)
  have test (g : G) : Measurable fun x : X => r.rel x (g • x) :=
    r.borel.mem.comp (measurable_id.prodMk (measurable_const_smul g))
  have b (g) : Measurable (ok g) := (test _).and (Measurable.forall fun a : ↥D =>
    (test _).imp (measurableSet_le (me.measurable.comp (measurable_const_smul g.val))
      (me.measurable.comp (measurable_const_smul a.val))).mem)
  have ex (x) : ∃ g, ok g x := by
    let T := Finset.univ.filter fun g : ↥D => r.rel x (g.val • x)
    have yes : T.Nonempty := ⟨⟨1,r.one⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simpa using r.eqv.refl x⟩⟩
    obtain ⟨i,hi,h⟩ := T.exists_min_image (fun g => e (g.val • x)) yes
    exact ⟨i,(Finset.mem_filter.mp hi).2,fun a ha => h a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)⟩
  obtain ⟨f,m,h⟩ := first (fun g x => g.val • x) (fun g => measurable_const_smul _) ok b ex
  have hit (x) : r.rel x (f x) := by
    obtain ⟨g,v,u⟩ := h x
    rw [u]
    exact v.1
  have low (x y) (l : r.rel x y) : e (f x) ≤ e y := by
    obtain ⟨g,v,u⟩ := h x
    obtain ⟨a,ha,rfl⟩ := r.moves _ _ l
    rw [u]
    exact v.2 ⟨_,ha⟩ l
  exact ⟨f,m,hit,fun x y v => me.injective (le_antisymm
    (low _ _ (r.eqv.trans v (hit y))) (low _ _ (r.eqv.trans (r.eqv.symm v) (hit x))))⟩

theorem measurable_count (Q : Finset G) (g : G) :
    Measurable fun x : X => count Q x (g • x) := by
  unfold count
  simp only [Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite ((measurable_const_smul i).eq (measurable_const_smul g)).setOf
    measurable_const measurable_const

/-- A Borel choice of a minimizing site. The result applies for every
tie rule returning a minimizer, as the probability estimate discards ties. -/
theorem chooseSite (Q : Finset G) (q : 1 ∈ Q) {J : ℕ}
    (u : X × ℕ → Fin J) (mu : ∀ i, Measurable fun x => (u (x,i)).val) :
    ∃ c : X → X, Measurable c ∧ (∀ x, ∃ t ∈ Q, t • x = c x) ∧
      ∀ x, ∃ l, (c x,l) ∈ keys Q x ∧ ∀ z ∈ keys Q x, u (c x,l) ≤ u z := by
  let S := ↥Q × ℕ
  let active (i : S) (x : X) := i.2 < count Q x (i.1.val • x)
  let key (i : S) (x : X) := (i.1.val • x,i.2)
  have mk (x : X) (z : X × ℕ) (hz : z ∈ keys Q x) : ∃ i, active i x ∧ key i x = z := by
    obtain ⟨z,l⟩ := z
    have h := (key_iff Q x z l).mp hz
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨htq,e⟩ := Finset.mem_filter.mp ht
    subst z
    exact ⟨(⟨_,htq⟩,l),h,rfl⟩
  let ok (i : S) (x : X) := active i x ∧ ∀ j, active j x → u (key i x) ≤ u (key j x)
  have ex x : ∃ i, ok i x := by
    have pos : (keys Q x).Nonempty := Finset.card_pos.mp (by
      rw [keys_card]; exact Finset.card_pos.mpr ⟨1,q⟩)
    obtain ⟨z,hz,lo⟩ := (keys Q x).exists_min_image u pos
    obtain ⟨i,hi,rfl⟩ := mk x z hz
    exact ⟨i,hi,fun j e => lo _ ((key_iff _ _ _ _).mpr e)⟩
  have ma (i : S) : Measurable (active i) :=
    (measurableSet_lt measurable_const (measurable_count Q i.1.val)).mem
  have score (i : S) : Measurable (fun x => (u (key i x)).val) :=
    (mu i.2).comp (measurable_const_smul i.1.val)
  have mb (i : S) : Measurable (ok i) :=
    (ma i).and (Measurable.forall fun j => (ma j).imp (measurableSet_le (score i) (score j)).mem)
  obtain ⟨c,b,h⟩ := first (fun i x => i.1.val • x) (fun _ => measurable_const_smul _) ok mb ex
  refine ⟨c,b,fun x => ?_,fun x => ?_⟩
  · obtain ⟨i,_,e⟩ := h x
    exact ⟨_,i.1.prop,e.symm⟩
  · obtain ⟨i,hi,e⟩ := h x
    rw [e]
    refine ⟨i.2,(key_iff _ _ _ _).mpr hi.1,?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mk x z hz
    exact hi.2 j hj

end Priority
end SparseErrors
