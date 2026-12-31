import Paper1.TupleLimits
import Paper1.Examples9
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Paper 1: clopen coverage and prescribed orbits (Sections 9.4 and 9.5)

For a clopen request `W` the relative definition of Section 1.3 and the matching equations of
Section 9.2 give the same set of tuples. For Theorem 9.5 we construct the dense invariant set
`D` and give an example in which its relatively clopen subsets are uncountable in number.
-/

namespace Paper1

open Topology TopologicalSpace

/-! ### Covering a clopen set (Section 9.4) -/

section Cover

variable {V ι : Type*} [TopologicalSpace V] {h : ι → PartialHomeomorph V V}
  {W U : Set V} {P : ι → Set V}

private theorem isClopen_label_image (f : PartialHomeomorph V V) (ht : IsClopen f.target)
    {A : Set V} (hA : IsClopen A) (hs : A ⊆ f.source) : IsClopen (f '' A) := by
  rw [f.image_eq_target_inter_inv_preimage hs]
  exact ⟨f.continuousOn_invFun.preimage_isClosed_of_isClosed ht.1 hA.1,
    f.continuousOn_invFun.isOpen_inter_preimage ht.2 hA.2⟩

/-- **Section 9.4.** Keep exactly the pairs meeting `W`. Both signed pieces have clopen traces
on `W`, even when the original matched set `U` is arbitrary. Pulling the negative trace back
by the label and adjoining the positive trace gives a clopen piece in the whole space. -/
theorem ClopenMatchingOn.ambient_cover (H : ClopenMatchingOn h U P)
    (hD : ∀ i, IsClopen (h i).source) (hW : IsClopen W) (hWU : W ⊆ U) :
    IsMatchingCover h W (fun i => {x ∈ P i | x ∈ W ∨ h i x ∈ W}) := by
  have hc : ∀ s, IsClopen (W ∩ piece h P s) := by
    intro s
    let j : W → U := fun x => ⟨x, hWU x.2⟩
    have hj : Continuous j := continuous_subtypeVal.subtype_mk _
    have ha := (H.clopen s).preimage hj
    rw [← Subtype.image_preimage_coe W (piece h P s)]
    exact ⟨hW.1.isClosedMap_subtypeVal _ ha.1, hW.2.isOpenMap_subtypeVal _ ha.2⟩
  let Q : ι → Set V := fun i => {x ∈ P i | x ∈ W ∨ h i x ∈ W}
  have inc : ∀ s, piece h Q s ⊆ piece h P s := by
    rintro ⟨i, _ | _⟩
    · exact Set.image_mono fun _ hx => hx.1
    · exact fun _ hx => hx.1
  refine ⟨fun i _ hx => H.dom i hx.1, fun i => ?_, ?_, ?_⟩
  · have eq : Q i = (W ∩ P i) ∪ (h i).symm '' (W ∩ h i '' P i) := by
      ext x
      constructor
      · rintro ⟨hx, hw | hw⟩
        · exact Or.inl ⟨hw, hx⟩
        · exact Or.inr ⟨_, ⟨hw, x, hx, rfl⟩, (h i).left_inv (H.dom i hx)⟩
      · rintro (⟨hw, hx⟩ | ⟨_, ⟨hw, y, hy, rfl⟩, rfl⟩)
        · exact ⟨hx, Or.inl hw⟩
        · rw [(h i).left_inv (H.dom i hy)]
          exact ⟨hy, Or.inr hw⟩
    change IsClopen (Q i)
    rw [eq]
    refine (hc (i, true)).union (isClopen_label_image (h i).symm (hD i) (hc (i, false)) ?_)
    rintro _ ⟨_, y, hy, rfl⟩
    exact (h i).map_source (H.dom i hy)
  · intro v s t hs ht
    exact (H.unique v (H.sub s (inc s hs))).unique (inc s hs) (inc t ht)
  · intro v hv
    obtain ⟨⟨i, _ | _⟩, hp, _⟩ := H.unique v (hWU hv)
    · obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨(i, false), x, ⟨hx, Or.inr hv⟩, rfl⟩
    · exact ⟨(i, true), hp, Or.inl hv⟩

/-- **Section 9.4.** Conversely, the ambient pieces give a clopen matching on their union. -/
theorem IsMatchingCover.clopenMatchingOn (H : IsMatchingCover h W P)
    (hR : ∀ i, IsClopen (h i).target) : ClopenMatchingOn h (⋃ s, piece h P s) P := by
  have hc : ∀ s, IsClopen (piece h P s) := by
    rintro ⟨i, _ | _⟩
    · exact isClopen_label_image (h i) (hR i) (H.clopen i) (H.sub i)
    · exact H.clopen i
  refine ⟨H.sub, Set.subset_iUnion _, fun s => (hc s).preimage continuous_subtypeVal, ?_⟩
  intro v hv
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hv
  exact ⟨s, hs, fun t ht => H.unique v t s ht hs⟩

end Cover

namespace SideData

variable {I X : Type*} [TopologicalSpace X] (S : SideData I X)

/-- **Section 9.4.** For a clopen request, matchability by the ambient pieces of Section 9.2
is equivalent to matchability in the relative sense of Section 1.3. -/
theorem matchable_iff (h : S.Tuples) {W : Set X} (hW : IsClopen W) :
    (∃ P, IsMatchingCover (S.label h) W P) ↔
      ∃ U, W ⊆ U ∧ ∃ P, ClopenMatchingOn (S.label h) U P := by
  constructor
  · rintro ⟨P, H⟩
    exact ⟨_, fun v hv => Set.mem_iUnion.2 (H.cover v hv), P, H.clopenMatchingOn S.isClopen_R⟩
  · rintro ⟨U, hWU, P, H⟩
    exact ⟨_, H.ambient_cover S.isClopen_D hW hWU⟩

/-- **Proposition 9.4, openness.** In any subspace of tuples the existence of a clopen matching
on some set containing `W` is a relatively open condition. -/
theorem isOpen_clopenMatchingOn [Finite I] [CompactSpace X] [T2Space X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] (T : Set S.Tuples) {W : Set X} (hW : IsClopen W) :
    IsOpen {h : T | ∃ U, W ⊆ U ∧ ∃ P, ClopenMatchingOn (S.label h) U P} := by
  simp only [← S.matchable_iff _ hW]
  exact (S.isOpen_matchable hW).preimage continuous_subtypeVal

end SideData

/-! ### The dense invariant set (Section 9.5) -/

/-- **Section 9.5.** Saturate a countable dense set together with a countable set `A` of
representatives of the prescribed orbits. -/
theorem prescribed_orbits {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X]
    [SeparableSpace X] [MulAction Γ X] {A : Set X} (hA : A.Countable) :
    ∃ D : SubMulAction Γ X, (D : Set X).Countable ∧ Dense (D : Set X) ∧
      ∀ x ∈ A, ∀ g : Γ, g • x ∈ D := by
  obtain ⟨B, hB, hd⟩ := exists_countable_dense X
  let D : SubMulAction Γ X :=
    { carrier := ⋃ g : Γ, (fun x : X => g • x) '' (A ∪ B)
      smul_mem' := by
        intro g x hx
        obtain ⟨h, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
        exact Set.mem_iUnion.2 ⟨g * h, y, hy, mul_smul g h y⟩ }
  exact ⟨D, Set.countable_iUnion (fun _ => (hA.union hB).image _),
    hd.mono (fun x hx => Set.mem_iUnion.2 ⟨1, x, Or.inr hx, one_smul Γ x⟩),
    fun x hx g => Set.mem_iUnion.2 ⟨g, x, Or.inl hx, rfl⟩⟩

/-- A free generator has infinite order. -/
theorem of_pow_injective :
    Function.Injective fun n : ℕ => (FreeGroup.of true : FreeGroup Bool) ^ n := by
  intro m n h
  have h1 := congrArg (FreeGroup.lift fun _ : Bool => Multiplicative.ofAdd (1 : ℤ)) h
  simp only [map_pow, FreeGroup.lift_apply_of] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simpa using h2

/-- **Section 9.5.** In the one-point compactification of the free group, each group point
is isolated by its own coordinate. Thus the countable dense invariant set has uncountably many
relatively clopen subsets. -/
theorem many_relative_clopens :
    (groupPoints : Set PointedGroup).Countable ∧ Dense (groupPoints : Set PointedGroup) ∧
      ¬ Countable {S : Set groupPoints // IsClopen S} := by
  have : Countable (FreeGroup Bool) := (FreeGroup.toWord_injective (α := Bool)).countable
  refine ⟨Set.countable_range _, CodeSpace.denseRange_lift, ?_⟩
  let d : FreeGroup Bool → groupPoints := fun x => ⟨CodeSpace.lift toPoint
    (fun _ : Unit => ({1} : Set (FreeGroup Bool))) x, ⟨x, rfl⟩⟩
  let O : FreeGroup Bool → Set groupPoints := fun g => {y | y.val.answer g () = true}
  have ho : ∀ g x, d x ∈ O g ↔ x = g := by
    intro g x
    refine (CodeSpace.answer_lift g () x).trans ?_
    change g⁻¹ * x = 1 ↔ x = g
    exact inv_mul_eq_one.trans eq_comm
  have hd : Function.Injective d := fun x y e => (ho y x).1 (by rw [e]; exact (ho _ _).2 rfl)
  have : DiscreteTopology groupPoints := by
    refine discreteTopology_iff_isOpen_singleton.2 ?_
    rintro ⟨_, x, rfl⟩
    change IsOpen ({d x} : Set groupPoints)
    have he : ({d x} : Set groupPoints) = O x := by
      ext ⟨_, y, rfl⟩
      change d y = d x ↔ d y ∈ O x
      exact hd.eq_iff.trans (ho x y).symm
    rw [he]
    exact (isOpen_discrete {true}).preimage
      ((CodeSpace.continuous_answer x () (j := toPoint)
        (B := fun _ : Unit => ({1} : Set (FreeGroup Bool)))).comp continuous_subtypeVal)
  intro h
  let k : ℕ → groupPoints := fun n => d (FreeGroup.of true ^ n)
  have hk : Function.Injective k := hd.comp of_pow_injective
  let e : Set ℕ → {S : Set groupPoints // IsClopen S} := fun S => ⟨k '' S, isClopen_discrete _⟩
  have he : Function.Injective e := fun _ _ h' => Set.image_injective.mpr hk (congrArg Subtype.val h')
  obtain ⟨t, ht⟩ := Countable.exists_injective_nat {S : Set groupPoints // IsClopen S}
  exact Function.cantor_injective (t ∘ e) (ht.comp he)

end Paper1
