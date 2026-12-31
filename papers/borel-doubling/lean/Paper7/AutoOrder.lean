import Paper7.AutoTheorem

/-!
# Paper 7, §9.1. The Borel order of a forest component

Nonnegative iterates of the successor give the order relation. Its domain
of comparability is exactly the component relation. There are no endpoints,
and each closed interval is a finite string of consecutive iterates.
-/

noncomputable section
open Classical Function

namespace Paper7.Auto

variable {I X : Type}

def Along (f : X → X) (x y : X) := ∃ n : ℕ, f^[n] x = y

namespace Along

variable {f : X → X} {x y z : X}

theorem refl (x : X) : Along f x x := ⟨0,rfl⟩

theorem trans (h : Along f x y) (h' : Along f y z) : Along f x z := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := h'
  exact ⟨m+n,Function.iterate_add_apply _ _ _ _⟩

theorem comparable (hi : Injective f) : (Along f x y ∨ Along f y x) ↔ Meet f x y := by
  constructor
  · rintro (⟨n,h⟩|⟨n,h⟩)
    · exact ⟨n,0,h⟩
    · exact ⟨0,n,h.symm⟩
  · rintro ⟨m,n,h⟩
    rcases le_total n m with e | e
    · left
      exact ⟨m-n,(hi.iterate n) (by rw [← iterate_add_apply,Nat.add_sub_of_le e,h])⟩
    · right
      exact ⟨n-m,(hi.iterate m) (by rw [← iterate_add_apply,Nat.add_sub_of_le e,h])⟩

theorem graph_borel [MeasurableSpace X] [MeasurableEq X] (hf : Measurable f) :
    MeasurableSet {p : X × X | Along f p.1 p.2} := by
  have he : {p : X × X | Along f p.1 p.2} = ⋃ n : ℕ, {p : X × X | f^[n] p.1 = p.2} := by
    ext; simp [Along]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_eq_fun ((hf.iterate n).comp measurable_fst) measurable_snd

/-- The interval to the nth successor consists of the first n+1 positions. -/
theorem interval (hi : Injective (fun n : ℕ => f^[n] x)) (n : ℕ) :
    {y | Along f x y ∧ Along f y (f^[n] x)} =
      Set.range (fun i : Fin (n+1) => f^[i.val] x) := by
  ext y
  constructor
  · rintro ⟨⟨k,rfl⟩,⟨j,h⟩⟩
    rw [← Function.iterate_add_apply] at h
    have e := hi h
    exact ⟨⟨k,by omega⟩,rfl⟩
  · rintro ⟨k,rfl⟩
    refine ⟨⟨k.val,rfl⟩,n-k.val,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)]

end Along

variable [MeasurableSpace X]

/-- A locally finite linear order without endpoints on each component. -/
structure ComponentOrder (Γ : SimpleGraph X) (f : X → X) : Prop where
  borel : MeasurableSet {p : X × X | Along f p.1 p.2}
  reflexive : ∀ x, Along f x x
  transitive : ∀ x y z, Along f x y → Along f y z → Along f x z
  antisymmetric : ∀ x y, Along f x y → Along f y x → x = y
  comparable : ∀ x y, (Along f x y ∨ Along f y x) ↔ Γ.Reachable x y
  finite : ∀ x y, {z | Along f x z ∧ Along f z y}.Finite
  next : ∀ x, Along f x (f x) ∧ x ≠ f x ∧
    ∀ y, Along f x y → Along f y (f x) → y = x ∨ y = f x
  previous : ∀ x, ∃ y, f y = x

variable [MeasurableEq X] [Fintype I] [LinearOrder I]

theorem Tree.component_order (T : Tree I X) (hm : Measurable T.next) :
    ComponentOrder (Meet.graph T.f) T.next := by
  have hi : Injective T.next := T.automorphism.injective
  refine ⟨Along.graph_borel hm,Along.refl,fun _ _ _ h h' => h.trans h',?_,
    fun x y => (Along.comparable hi).trans (T.one_orbit x y),?_,?_,T.automorphism.surjective⟩
  · rintro x _ ⟨m,rfl⟩ ⟨n,h⟩
    rw [← iterate_add_apply] at h
    have he : n+m = 0 := T.iterate_injective x h
    rw [show m = 0 by omega]
    rfl
  · intro x y
    by_cases h : Along T.next x y
    · obtain ⟨n,rfl⟩ := h
      rw [Along.interval (T.iterate_injective x) n]
      exact Set.finite_range _
    · exact Set.finite_empty.subset fun z hz => (h (hz.1.trans hz.2)).elim
  · intro x
    refine ⟨⟨1,rfl⟩,(T.next_not_periodic x (n := 1) (by decide)).symm,?_⟩
    rintro _ ⟨m,rfl⟩ ⟨n,h⟩
    rw [← iterate_add_apply] at h
    have he : n+m = 1 := T.iterate_injective x h
    rcases show m = 0 ∨ m = 1 by omega with hm | hm
    · exact Or.inl (by rw [hm]; rfl)
    · exact Or.inr (by rw [hm]; rfl)

theorem Ranked.borel_component_order [TopologicalSpace X] [BorelSpace X]
    (D : Ranked I X) (hg : ∀ i, Continuous (D.g i)) (hg' : ∀ i, Continuous (D.g i).symm)
    (ha : Regular D.a) : ComponentOrder (Meet.graph D.f) D.tree.next :=
  D.tree.component_order (D.measurable_next hg hg' ha)

end Paper7.Auto

