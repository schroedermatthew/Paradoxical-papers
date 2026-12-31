import Paper1.Tuples
import Paper1.Theorem91

/-!
# Paper 1: Proposition 9.4, the category argument for tuples

`exists_generic_tuples` is the core of Proposition 9.4 for a subspace of tuples that is a `G_δ` and closed
under extensions. The proposition itself is in `Paper1/Proposition94.lean`.
-/

namespace Paper1

open Topology TopologicalSpace

namespace SideData

variable {I X : Type*} [TopologicalSpace X] (S : SideData I X)

/-! ### The system of a matching -/

/-- The system of a matching along the labels, for the free product of one two-element group per index. -/
noncomputable def system (I : Type*) [Fintype I] : System (Flips I) (Unit ⊕ I) I :=
  Presentation.matchingSystem (fun _ => ()) (fun _ => ()) Flips.of

/-- The constants: the set to be covered and the domains. -/
def consts (W : Set X) : Unit ⊕ I → Set X
  | Sum.inl _ => W
  | Sum.inr i => S.D i

theorem isClopen_consts {W : Set X} (hW : IsClopen W) : ∀ k, IsClopen (S.consts W k) := by
  rintro (_ | i)
  · exact hW
  · exact S.isClopen_D i

/-- The solutions of the system by arbitrary sets are the ordinary matchings that cover `W`. -/
theorem solves_iff_cover [Fintype I] (h : S.Tuples) {W : Set X} {P : I → Set X} :
    Solves (Z := (S.action h).Space) (system I) (S.consts W) P ↔ IsOrdinaryCover (S.label h) W P := by
  refine (Presentation.solves_matchingSystem (Z := (S.action h).Space)).trans ?_
  have key : ∀ a (z : X), z ∈ (Presentation.pieceExpr (J := Unit) Flips.of a).eval
      (Z := (S.action h).Space) (S.consts W) P ↔ z ∈ piece (S.label h) P a := by
    rintro ⟨i, _ | _⟩ z
    · constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (S.action_of h i x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, S.action_of h i x⟩
    · exact Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v a b ha hb => ?_, fun v hv => ?_⟩
    · by_contra hab
      exact h2 a b hab (Subsingleton.elim _ _) v ((key a v).2 ha) ((key b v).2 hb)
    · obtain ⟨a, _, ha⟩ := h3 () v hv
      exact ⟨a, (key a v).1 ha⟩
  · intro hP
    refine ⟨hP.sub, fun a b hab _ z ha hb =>
      hab (hP.unique z a b ((key a z).1 ha) ((key b z).1 hb)), fun _ z hz => ?_⟩
    obtain ⟨a, ha⟩ := hP.cover z hz
    exact ⟨a, Subsingleton.elim _ _, (key a z).2 ha⟩

/-- The clopen solutions of the system are the clopen matchings that cover `W`. -/
theorem solvable_iff [Fintype I] (h : S.Tuples) {W : Set X} :
    (S.action h).Solvable (system I) (S.consts W) ↔ ∃ P, IsMatchingCover (S.label h) W P := by
  constructor
  · rintro ⟨P, hP, hs⟩
    have h1 := (S.solves_iff_cover h).1 hs
    exact ⟨P, h1.sub, hP, h1.unique, h1.cover⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, hP.clopen, (S.solves_iff_cover h).2 hP.ordinary⟩

/-- **The tuples with a clopen matching that covers `W` form an open set.** -/
theorem isOpen_matchable [Finite I] [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X] {W : Set X}
    (hW : IsClopen W) : IsOpen {h : S.Tuples | ∃ P, IsMatchingCover (S.label h) W P} := by
  haveI := Fintype.ofFinite I
  have h1 := (Act.isOpen_solvable (system I) (S.isClopen_consts hW)).preimage
    S.isInducing_action.continuous
  simpa only [Set.preimage_setOf_eq, S.solvable_iff] using h1

/-! ### Extensions of a tuple -/

/-- **An extension of the tuple `h`** by a continuous map `q` from `X` onto itself that respects the
domains and the ranges. The approximations in the proof of Proposition 9.4 are such extensions. -/
structure Extends (h' h : S.Tuples) (q : X → X) : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  map_swap : ∀ i x, q (swap (h' i) x) = swap (h i) (q x)
  mem_D : ∀ i x, q x ∈ S.D i ↔ x ∈ S.D i
  mem_R : ∀ i x, q x ∈ S.R i ↔ x ∈ S.R i

/-- The set `T` of tuples contains all extensions of its members. -/
def ClosedUnderExtensions (T : Set S.Tuples) : Prop :=
  ∀ h ∈ T, ∀ h' q, S.Extends h' h q → h' ∈ T

/-- **Approximation** (proof of Proposition 9.4). A tuple in `T` with an ordinary matching that covers `W`
is a limit of tuples in `T` with a clopen matching that covers `W`. -/
theorem mem_closure_of_cover [Finite I] [IsCantor X] {T : Set S.Tuples}
    (hT : S.ClosedUnderExtensions T) (h : T) {W : Set X} (hW : IsClopen W) {P : I → Set X}
    (hP : IsOrdinaryCover (S.label h) W P) :
    h ∈ closure {h' : T | ∃ P, IsMatchingCover (S.label h') W P} := by
  haveI := Fintype.ofFinite I
  have hgen : ∀ i (x : (S.action h).Space), Flips.of i • x = swap ((h : S.Tuples) i) x :=
    S.action_of h
  have hc : ∀ k, IsClopen (X := (S.action h).Space) (S.consts W k) := S.isClopen_consts hW
  -- encode the matching
  obtain ⟨Y, _, _, _, _, _, _, π, s, hπ, ⟨hs, hsm, hsj⟩, Q, hQ, hQs⟩ :=
    exists_extension_of_solution hc
      (j := (MulActionHom.id (Flips I) : (S.action h).Space →[Flips I] (S.action h).Space))
      Function.surjective_id.denseRange ((S.solves_iff_cover h).2 hP)
  have hπs : ∀ (i : I) (y : Y), π (Flips.of i • y) = swap ((h : S.Tuples) i) (π y) := fun i y =>
    (hπ.map_smul _ y).trans (hgen i _)
  -- the lifted involutions fix the points over the complement of the domain and the range
  have h2 : ∀ (i : I) (y : Y), π y ∉ S.D i → π y ∉ S.R i → Flips.of i • y = y := by
    intro i y hD hR
    have hcl : IsClosed {y : Y | (π y ∈ S.D i ∨ π y ∈ S.R i) ∨ Flips.of i • y = y} :=
      (((S.isClopen_D i).1.preimage hπ.continuous).union
        ((S.isClopen_R i).1.preimage hπ.continuous)).union
          (isClosed_eq (continuous_const_smul _) continuous_id)
    have h3 := hs.induction_on (p := fun y : Y => (π y ∈ S.D i ∨ π y ∈ S.R i) ∨
      Flips.of i • y = y) y hcl fun x => by
        by_cases hx : (x : X) ∈ S.D i ∨ (x : X) ∈ S.R i
        · left
          rw [hsj]
          exact hx
        · right
          rw [← hsm, hgen]
          exact congrArg s (swap_outside _ (fun h => hx (Or.inl h)) fun h => hx (Or.inr h))
    exact h3.resolve_left fun h => h.elim hD hR
  haveI : Nonempty Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (S.action h).Space)
    exact ⟨s x⟩
  have hfst : IsExtension (Flips I) (fun y : Y × TrivialCantor => π y.1) :=
    ⟨hπ.continuous.comp continuous_fst, hπ.surjective.comp Prod.fst_surjective,
      fun g y => hπ.map_smul g y.1⟩
  have hc' : ∀ k : I ⊕ I, IsClopen (Sum.elim S.D S.R k) := by
    rintro (i | i)
    · exact S.isClopen_D i
    · exact S.isClopen_R i
  have key := mem_closure_solvable_on (T := T) (ρ := fun h' : T => S.action h')
    (S.isInducing_action.comp IsInducing.subtypeVal) h hfst (S.isClopen_consts hW) hc'
    ⟨fun i => Prod.fst ⁻¹' Q i, fun i => (hQ i).preimage continuous_fst,
      hQs.preimage (s := (Prod.fst : Y × TrivialCantor → Y)) fun _ _ => rfl⟩ ?_
  · simpa only [S.solvable_iff] using key
  -- the transported action comes from a tuple in `T`
  intro b hb
  have hD : ∀ i x, π (b.symm x).1 ∈ S.D i ↔ x ∈ S.D i := fun i x => by
    have h3 := hb (Sum.inl i) (b.symm x)
    rw [b.apply_symm_apply] at h3
    exact h3.symm
  have hR : ∀ i x, π (b.symm x).1 ∈ S.R i ↔ x ∈ S.R i := fun i x => by
    have h3 := hb (Sum.inr i) (b.symm x)
    rw [b.apply_symm_apply] at h3
    exact h3.symm
  have hmap : ∀ i x, π (b.symm ((Act.conj b).map (Flips.of i) x)).1 =
      swap ((h : S.Tuples) i) (π (b.symm x).1) := fun i x => by
    rw [Act.conj_map, b.symm_apply_apply]
    exact hπs i _
  have h4 : S.IsTupleAction (Act.conj b) := by
    intro i
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_⟩
    · rw [← hR, hmap]
      exact swap_mem_right _ ((hD i x).2 hx)
    · rw [← hD, hmap]
      exact swap_mem_left (S.disjoint_DR i) _ ((hR i x).2 hx)
    · have h5 : Flips.of i • b.symm x = b.symm x :=
        Prod.ext (h2 i _ (fun h => hx ((hD i x).1 h)) fun h => hx' ((hR i x).1 h)) rfl
      rw [Act.conj_map, h5, b.apply_symm_apply]
  obtain ⟨h', hh'⟩ : Act.conj b ∈ Set.range S.action := by
    rw [S.range_action]
    exact h4
  refine ⟨⟨h', hT h h.2 h' (fun x => π (b.symm x).1) ⟨?_, ?_, fun i x => ?_, hD, hR⟩⟩, hh'⟩
  · exact hπ.continuous.comp (continuous_fst.comp b.symm.continuous)
  · exact hπ.surjective.comp (Prod.fst_surjective.comp b.symm.surjective)
  · rw [← hmap, ← hh', S.action_of]

/-- **The category argument for tuples** (proof of Proposition 9.4). Let the set `T` of tuples be a `G_δ`
that contains all extensions of its members. For the tuples in a dense `G_δ` of `T`, every clopen set that
is covered by an ordinary matching is covered by a clopen matching. -/
theorem exists_generic_tuples [Finite I] [IsCantor X] {T : Set S.Tuples} (hG : IsGδ T)
    (hT : S.ClosedUnderExtensions T) : ∃ 𝒢 : Set T, IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ h ∈ 𝒢, ∀ W : Set X,
      IsClopen W → (∃ P, IsOrdinaryCover (S.label h) W P) →
        ∃ P, IsMatchingCover (S.label h) W P := by
  haveI : PolishSpace T := hG.polishSpace
  haveI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_generic
    (V := fun W : Clopens X => {h : T | ∃ P, IsMatchingCover (S.label h) (W : Set X) P})
    fun W => (S.isOpen_matchable W.isClopen).preimage continuous_subtype_val
  refine ⟨𝒢, h1, h2, fun h hh W hW hP => ?_⟩
  obtain ⟨P, hP⟩ := hP
  exact h3 h hh ⟨W, hW⟩ (S.mem_closure_of_cover hT h hW hP)

end SideData

end Paper1
