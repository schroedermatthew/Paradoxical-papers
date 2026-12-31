import InvariantSampling.Involutions

/-! §3. A selector exists if every class has an isolated point. -/
open TopologicalSpace Filter Set Topology
namespace InvariantSampling
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

theorem Enumeration.select [MeasurableEq X] (a : Enumeration E)
    (U : ℕ → Set X) (m : ∀ n, MeasurableSet (U n))
    (h : ∀ x, ∃ n y, E.r x y ∧ y ∈ U n ∧ ∀ z, E.r x z → z ∈ U n → z = y) :
    Menus.Smooth E := by
  classical
  let P (n : ℕ) (x : X) := ∃ y, E.r x y ∧ y ∈ U n ∧ ∀ z, E.r x z → z ∈ U n → z = y
  have mp (n) : MeasurableSet {x | P n x} := by
    let Q (i : ℕ) (x : X) := a.T i x ∈ U n ∧ ∀ j, a.T j x ∈ U n → a.T j x = a.T i x
    have mq (i) : Measurable (Q i) :=
      ((a.meas i (m n)).mem).and (Measurable.forall fun j =>
        (a.meas j (m n)).mem.imp ((a.meas j).eq (a.meas i)))
    have eq : P n = fun x => ∃ i, Q i x := by
      funext x
      apply propext
      constructor
      · rintro ⟨y,hy,uy,uni⟩
        obtain ⟨i,rfl⟩ := (a.covers _ _).mp hy
        exact ⟨i,uy,fun j => uni _ ((a.covers _ _).mpr ⟨j,rfl⟩)⟩
      · rintro ⟨i,hi,uni⟩
        refine ⟨_,(a.covers _ _).mpr ⟨i,rfl⟩,hi,fun z hz => ?_⟩
        obtain ⟨j,rfl⟩ := (a.covers _ _).mp hz
        exact uni j
    rw [eq]
    exact (Measurable.exists mq).setOf
  let n (x : X) := Nat.find (h x)
  have mn : Measurable n := measurable_find h mp
  have inv (x y : X) (e : E.r x y) : n x = n y := by
    have iff (i : ℕ) : P i x ↔ P i y := by
      have H (z : X) : E.r x z ↔ E.r y z := ⟨E.trans (E.symm e),E.trans e⟩
      simp only [P,H]
    exact le_antisymm (Nat.find_min' (h x) ((iff _).mpr (Nat.find_spec (h y))))
      (Nat.find_min' (h y) ((iff _).mp (Nat.find_spec (h x))))
  let R (i : ℕ) (x : X) := a.T i x ∈ U (n x)
  have hr (x) : ∃ i, R i x := by
    obtain ⟨y,hy,uy,_⟩ := Nat.find_spec (h x)
    obtain ⟨i,rfl⟩ := (a.covers _ _).mp hy
    exact ⟨i,uy⟩
  have mr (i) : MeasurableSet {x | R i x} := by
    have eq : {x | R i x} = ⋃ j, {x | n x = j} ∩ a.T i ⁻¹' U j := by
      ext x
      simp [R]
    rw [eq]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun mn measurable_const).inter (a.meas i (m j))
  let f (x : X) := a.T (Nat.find (hr x)) x
  have rel (x) : E.r x (f x) := (a.covers _ _).mpr ⟨_,rfl⟩
  refine ⟨f,Measurable.find a.meas mr hr,rel,fun x y e => ?_⟩
  obtain ⟨z,_,_,un⟩ := Nat.find_spec (h x)
  exact (un _ (rel x) (Nat.find_spec (hr x))).trans
    (un _ (E.trans e (rel y)) (show f y ∈ U (n x) by
      rw [inv x y e]; exact Nat.find_spec (hr y))).symm

theorem Enumeration.crowded [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    (a : Enumeration E) (ns : ¬ Menus.Smooth E) :
    ∃ z : X, ∀ s ∈ 𝓝 z, ∀ b : Set X, b.Finite → ∃ y ∈ s, E.r z y ∧ y ∉ b := by
  classical
  obtain ⟨B,c,_,basis⟩ := exists_countable_basis X
  have : Countable B := c.to_subtype
  obtain ⟨u,onto⟩ := exists_surjective_nat (Option B)
  let U (n) := (u n).elim ∅ Subtype.val
  have m (n) : MeasurableSet (U n) := by
    unfold U
    cases u n with
    | none => exact MeasurableSet.empty
    | some t => exact (basis.isOpen t.prop).measurableSet
  by_contra! bad
  apply ns
  apply a.select U m
  intro x
  obtain ⟨s,hs,b,fb,hb⟩ := bad x
  have h : s ∩ (b \ {x})ᶜ ∈ 𝓝 x :=
    inter_mem hs ((fb.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
  obtain ⟨t,ht,xt,sub⟩ := basis.mem_nhds_iff.mp h
  obtain ⟨i,hi⟩ := onto (some ⟨t,ht⟩)
  have eq : U i = t := by simp [U,hi]
  refine ⟨i,x,E.refl x,eq.symm ▸ xt,?_⟩
  intro y e hy
  obtain ⟨ys,yn⟩ := sub (eq ▸ hy)
  by_contra ne
  exact yn ⟨hb y ys e,ne⟩

end InvariantSampling
