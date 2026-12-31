import Paper1.SingletonFibers
import Paper1.Presentations

/-!
# Paper 1: Theorem 9.5, prescribed singleton fibers

`theorem95` is Theorem 9.5. Its conclusions for the extension are collected in `IsFineExtension`.
-/

namespace Paper1

open Topology TopologicalSpace

universe u v

/-! ### Restricting the inequalities to a union of components -/

section Restrict

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {φ : V' → V}

/-- `φ` embeds the graph `G'` into `G` as a union of components. -/
structure IsUnionOfComponents (G' : SimpleGraph V') (G : SimpleGraph V) (φ : V' → V) : Prop where
  injective : Function.Injective φ
  adj_iff : ∀ x y, G.Adj (φ x) (φ y) ↔ G'.Adj x y
  closed : ∀ x v, G.Adj (φ x) v → ∃ y, φ y = v

/-- A Tutte margin restricts to a union of components. -/
theorem TutteMargin.restrict (hφ : IsUnionOfComponents G' G φ) {W : Set V} {e : ℝ}
    (hT : TutteMargin G W e) : TutteMargin G' (φ ⁻¹' W) e := by
  classical
  intro S C hS hC
  have hodd : ∀ c ∈ C, IsOddComp G W (S.image φ) (c.image φ) := by
    intro c hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hφ.injective]
      exact (hC c hc).odd
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (hC c hc).sub y hy
    · intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, hz, h⟩ := Finset.mem_image.1 hx'
      rw [hφ.injective h] at hz
      exact (hC c hc).disj y hy hz
    · let f : G'.induce (c : Set V') →g G.induce ((c.image φ : Finset V) : Set V) :=
        { toFun := fun x => ⟨φ x, Finset.mem_coe.2 (Finset.mem_image_of_mem φ x.2)⟩
          map_rel' := fun {x y} h => (hφ.adj_iff x y).2 h }
      refine (hC c hc).conn.map f ?_
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ⟨⟨y, hy⟩, rfl⟩
    · intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', rfl⟩ := hφ.closed x' y hxy
      exact ((hC c hc).closed x' hx' y' hy ((hφ.adj_iff _ _).1 hxy)).imp
        (Finset.mem_image_of_mem φ) (Finset.mem_image_of_mem φ)
  have h := hT (S.image φ) (C.image (Finset.image φ))
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact hS y hy)
    (fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      exact hodd d hd)
  rw [Finset.card_image_of_injective _ hφ.injective,
    Finset.card_image_of_injective _ (Finset.image_injective hφ.injective),
    Finset.sum_image fun _ _ _ _ h => Finset.image_injective hφ.injective h] at h
  simp only [Finset.card_image_of_injective _ hφ.injective] at h
  exact h

/-- The strict Hall condition restricts to a union of components. -/
theorem StrictHall.restrict (hφ : IsUnionOfComponents G' G φ) {A : Set V} {η : ℝ}
    (h : StrictHall G A η) : StrictHall G' (φ ⁻¹' A) η := by
  classical
  intro E hE
  have h1 := h (E.image φ) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hE y hy
  have h2 : {y | ∃ x ∈ E.image φ, G.Adj x y} = φ '' {y | ∃ x ∈ E, G'.Adj x y} := by
    ext v
    constructor
    · rintro ⟨x, hx, hxv⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, rfl⟩ := hφ.closed x' v hxv
      exact ⟨y, ⟨x', hx', (hφ.adj_iff _ _).1 hxv⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
      exact ⟨φ x, Finset.mem_image_of_mem _ hx, (hφ.adj_iff _ _).2 hxy⟩
  rwa [h2, Set.ncard_image_of_injective _ hφ.injective,
    Finset.card_image_of_injective _ hφ.injective] at h1

/-- The strict Hall condition on both sides, for arbitrary finite sets of vertices. -/
theorem hallOn_of_sides {W A : Set V} (hW : ∀ x y, G.Adj x y → y ∈ W)
    (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ} (hA : StrictHall G A η)
    (hB : StrictHall G (W \ A) η) : HallOn G W η := by
  classical
  intro E Y hE hY
  have h1 : (1 + η) * ((E.filter fun x => x ∈ A).card : ℝ) ≤ (Y.filter fun y => ¬y ∈ A).card := by
    refine (hA _ fun x hx => (Finset.mem_filter.1 hx).2).trans ?_
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
    rintro y ⟨x, hx, hxy⟩
    obtain ⟨hxE, hxA⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hY x hxE y (hW x y hxy) hxy, (hbip x y hxy).1 hxA⟩)
  have h2 : (1 + η) * ((E.filter fun x => ¬x ∈ A).card : ℝ) ≤ (Y.filter fun y => y ∈ A).card := by
    refine (hB _ fun x hx => ⟨hE x (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩).trans ?_
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Finset.finite_toSet _))
    rintro y ⟨x, hx, hxy⟩
    obtain ⟨hxE, hxA⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hY x hxE y (hW x y hxy) hxy, ?_⟩)
    by_contra hyA
    exact hxA ((hbip x y hxy).2 hyA)
  have h3 : ((E.filter fun x => x ∈ A).card : ℝ) + (E.filter fun x => ¬x ∈ A).card = E.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := E) fun x => x ∈ A
  have h4 : ((Y.filter fun y => y ∈ A).card : ℝ) + (Y.filter fun y => ¬y ∈ A).card = Y.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Y) fun y => y ∈ A
  rw [← h3, ← h4, mul_add]
  linarith

end Restrict

/-! ### Presentations on an extension -/

namespace Presentation

variable {Γ J I Z Y : Type*} [Group Γ] [MulAction Γ Z] [MulAction Γ Y] [TopologicalSpace J]
  [TopologicalSpace Z] [TopologicalSpace Y] {s : Z → Y}

/-- **The presentation pulled back** along a continuous equivariant map `s`. -/
def pull (R : Presentation Γ J I Y) (hs : Continuous s) (hsm : ∀ (g : Γ) z, s (g • z) = g • s z) :
    Presentation Γ J I Z where
  vert := Prod.map id s ⁻¹' R.vert
  src := R.src
  tgt := R.tgt
  move := R.move
  dom i := s ⁻¹' R.dom i
  isClopen_vert := R.isClopen_vert.preimage (continuous_id.prodMap hs)
  isClopen_dom i := (R.isClopen_dom i).preimage hs
  src_mem i z hz := R.src_mem i (s z) hz
  tgt_mem i z hz := by
    change (R.tgt i, s (R.move i • z)) ∈ R.vert
    rw [hsm]
    exact R.tgt_mem i (s z) hz
  loopless i z hz h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine R.loopless i (s z) hz (Prod.ext h1 ?_)
    rw [← hsm]
    exact congrArg s h2

variable [ContinuousConstSMul Γ Z] [ContinuousConstSMul Γ Y]

/-- The labels commute with the pullback. -/
theorem label_pull (R : Presentation Γ J I Y) (hs : Continuous s)
    (hsm : ∀ (g : Γ) z, s (g • z) = g • s z) (i : I) (p : J × Z) :
    R.label i (Prod.map id s p) = Prod.map id s ((R.pull hs hsm).label i p) :=
  Prod.ext rfl (hsm (R.move i) p.2).symm

/-- Along an injective equivariant map the graph pulls back to a union of components. -/
theorem isUnionOfComponents_pull (R : Presentation Γ J I Y) (hs : Continuous s)
    (hsm : ∀ (g : Γ) z, s (g • z) = g • s z) (hinj : Function.Injective s) :
    IsUnionOfComponents (labelGraph (R.pull hs hsm).label) (labelGraph R.label)
      (Prod.map id s) := by
  have hφ : Function.Injective (Prod.map id s : J × Z → J × Y) :=
    Function.injective_id.prodMap hinj
  have hlabel := R.label_pull hs hsm
  have key : ∀ p q, (∃ i, Prod.map id s p ∈ (R.label i).source ∧
      R.label i (Prod.map id s p) = Prod.map id s q) ↔
        ∃ i, p ∈ ((R.pull hs hsm).label i).source ∧ (R.pull hs hsm).label i p = q := by
    intro p q
    refine exists_congr fun i => and_congr Iff.rfl ?_
    rw [hlabel]
    exact hφ.eq_iff
  refine ⟨hφ, fun p q => ?_, fun p v h => ?_⟩
  · unfold labelGraph
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key, hφ.ne_iff]
  · obtain ⟨_, ⟨i, _, rfl⟩ | ⟨i, hv, h1⟩⟩ := h
    · exact ⟨_, (hlabel i p).symm⟩
    · refine ⟨(R.src i, (R.move i)⁻¹ • p.2), Prod.ext hv.1.symm ?_⟩
      change s ((R.move i)⁻¹ • p.2) = v.2
      rw [hsm, inv_smul_eq_iff]
      exact (congrArg Prod.snd h1).symm

end Presentation

/-! ### Theorem 9.5 -/

section Theorem95

/-- **The conclusions of Theorem 9.5** for a map `π : Y → X` and a map `s : D → Y`. -/
structure IsFineExtension {Γ : Type*} {X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y]
    (D : SubMulAction Γ X) (π : Y → X) (s : D → Y) : Prop where
  compact : CompactSpace Y
  metrizable : MetrizableSpace Y
  zeroDimensional : ZeroDimensionalSpace Y
  extension : IsExtension Γ π
  /-- Part 1: for `x ∈ D` the only point over `x` is `s x`. -/
  fibers : SingletonFibers π s
  /-- Part 1: the lifts are dense. -/
  dense : DenseRange s
  /-- Part 1: the lifts form a copy of `D`. -/
  embedding : IsEmbedding s
  /-- Part 2: a finite system with clopen constants on `Y` has a clopen solution on `Y` exactly when it
  has a relatively clopen solution on the copy of `D`. -/
  systems : ∀ (k n : ℕ) (𝓢 : System Γ (Fin k) (Fin n)) (c : Fin k → Set Y), (∀ i, IsClopen (c i)) →
    ((∃ P : Fin n → Set Y, (∀ i, IsClopen (P i)) ∧ Solves 𝓢 c P) ↔
      ∃ Q : Fin n → Set D, (∀ i, IsClopen (Q i)) ∧ Solves 𝓢 (fun i => s ⁻¹' c i) Q)
  /-- Part 3, without sides: a positive Tutte margin on the copies of `D` gives a clopen perfect
  matching on `Y`. -/
  tutte : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Y) (e : ℝ), 0 < e →
    TutteMargin (labelGraph (R.pull embedding.continuous (fibers.section_smul extension)).label)
      (Prod.map id s ⁻¹' R.vert) e → ∃ P, IsMatchingCover R.label R.vert P
  /-- Part 3, one side: the labels go between the clopen set `A` and its complement, and the strict Hall
  condition holds for finite subsets of `A` on the copies of `D`. Then a clopen matching on `Y` covers
  `A`. -/
  hall_one_side : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Y) (A : Set (Fin m × Y)) (η : ℝ),
    IsClopen A → (∀ p q, (labelGraph R.label).Adj p q → (p ∈ A ↔ q ∉ A)) → 0 < η →
    StrictHall (labelGraph (R.pull embedding.continuous (fibers.section_smul extension)).label)
      (Prod.map id s ⁻¹' A) η → ∃ P, IsMatchingCover R.label A P
  /-- Part 3, both sides `A` and `R.vert \ A`. -/
  hall_both_sides : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Y) (A : Set (Fin m × Y)) (η : ℝ),
    (∀ p q, (labelGraph R.label).Adj p q → (p ∈ A ↔ q ∉ A)) → 0 < η →
    StrictHall (labelGraph (R.pull embedding.continuous (fibers.section_smul extension)).label)
      (Prod.map id s ⁻¹' A) η →
    StrictHall (labelGraph (R.pull embedding.continuous (fibers.section_smul extension)).label)
      (Prod.map id s ⁻¹' (R.vert \ A)) η → ∃ P, IsMatchingCover R.label R.vert P
  /-- Part 3: the inequalities on all of `Y` imply the inequalities on the copies of `D`. -/
  restrict : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Y), IsUnionOfComponents
    (labelGraph (R.pull embedding.continuous (fibers.section_smul extension)).label)
    (labelGraph R.label) (Prod.map id s)

namespace IsFineExtension

variable {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y] {D : SubMulAction Γ X}
  {π : Y → X} {s : D → Y} {m r : ℕ}

/-- Part 3 without sides, with the inequality on all of `Y`. -/
theorem tutte_full (h : IsFineExtension D π s) (R : Presentation Γ (Fin m) (Fin r) Y) {e : ℝ}
    (he : 0 < e) (hT : TutteMargin (labelGraph R.label) R.vert e) :
    ∃ P, IsMatchingCover R.label R.vert P :=
  h.tutte m r R e he (hT.restrict (h.restrict m r R))

/-- Part 3 for one side, with the inequality on all of `Y`. -/
theorem hall_one_side_full (h : IsFineExtension D π s) (R : Presentation Γ (Fin m) (Fin r) Y)
    {A : Set (Fin m × Y)} (hA : IsClopen A)
    (hbip : ∀ p q, (labelGraph R.label).Adj p q → (p ∈ A ↔ q ∉ A)) {η : ℝ} (hη : 0 < η)
    (hH : StrictHall (labelGraph R.label) A η) : ∃ P, IsMatchingCover R.label A P :=
  h.hall_one_side m r R A η hA hbip hη (hH.restrict (h.restrict m r R))

/-- Part 3 for both sides, with the inequality on all of `Y`. -/
theorem hall_both_sides_full (h : IsFineExtension D π s) (R : Presentation Γ (Fin m) (Fin r) Y)
    {A : Set (Fin m × Y)} (hbip : ∀ p q, (labelGraph R.label).Adj p q → (p ∈ A ↔ q ∉ A)) {η : ℝ}
    (hη : 0 < η) (hH : StrictHall (labelGraph R.label) A η)
    (hH' : StrictHall (labelGraph R.label) (R.vert \ A) η) :
    ∃ P, IsMatchingCover R.label R.vert P :=
  h.hall_both_sides m r R A η hbip hη (hH.restrict (h.restrict m r R))
    (hH'.restrict (h.restrict m r R))

/-- The points of `X` with singleton fibers form a dense `G_δ` (proof of Theorem 9.5). -/
theorem singleton_fibers_generic [T2Space X] (h : IsFineExtension D π s) (hD : Dense (D : Set X)) :
    IsGδ {x : X | ∀ y y', π y = x → π y' = x → y = y'} ∧
      Dense {x : X | ∀ y y', π y = x → π y' = x → y = y'} := by
  haveI := h.compact
  haveI := h.metrizable
  refine ⟨isGδ_singleton_fibers h.extension.continuous, hD.mono fun x hx y y' hy hy' => ?_⟩
  rw [(h.fibers ⟨x, hx⟩ y).1 hy, (h.fibers ⟨x, hx⟩ y').1 hy']

end IsFineExtension

variable {Γ : Type u} {X : Type v} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
  [ContinuousConstSMul Γ X] {D : SubMulAction Γ X}

/-- A clopen matching on the copies of `D` gives one on the extension. This is part 2 for the system of
the matching. -/
theorem Fine.exists_cover [CompactSpace X] [ZeroDimensionalSpace X] {J I : Type*} [Fintype J] [Fintype I]
    [TopologicalSpace J] [DiscreteTopology J] (R : Presentation Γ J I (Fine D)) {A : Set (J × Fine D)}
    (hA : IsClopen A)
    (hs : Continuous (Fine.lift D)) (hsm : ∀ (g : Γ) x, Fine.lift D (g • x) = g • Fine.lift D x)
    (h : ∃ P, IsMatchingCover (R.pull hs hsm).label (Prod.map id (Fine.lift D) ⁻¹' A) P) :
    ∃ P, IsMatchingCover R.label A P := by
  rw [Presentation.exists_cover_iff] at h ⊢
  have e : (R.pull hs hsm).consts (Prod.map id (Fine.lift D) ⁻¹' A) =
      fun k => Fine.lift D ⁻¹' R.consts A k := by
    funext k
    cases k <;> rfl
  rw [e] at h
  refine (Fine.exists_clopen_solution_iff _ fun k => ?_).2 h
  cases k with
  | inl j => exact hA.preimage (continuous_const.prodMk continuous_id)
  | inr i => exact R.isClopen_dom i

/-- **Theorem 9.5 (prescribed singleton fibers).** A countable group acts by homeomorphisms on a compact
metrizable zero-dimensional space `X`, and `D` is a countable dense invariant subset. There is an
extension `π : Y → X` with the properties in `IsFineExtension`. If `X` has no isolated points, neither
has `Y`. Freeness and minimality each pass from `X` to `Y`. -/
theorem theorem95 [Countable Γ] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    (hDc : (D : Set X).Countable) (hD : Dense (D : Set X)) :
    ∃ (Y : Type (max u v)) (_ : TopologicalSpace Y) (_ : MulAction Γ Y)
      (_ : ContinuousConstSMul Γ Y) (π : Y → X) (s : D → Y), IsFineExtension D π s ∧
        ((∀ x : X, ¬IsOpen ({x} : Set X)) → ∀ y : Y, ¬IsOpen ({y} : Set Y)) ∧
        (IsFreeAction Γ X → IsFreeAction Γ Y) ∧
        (MulAction.IsMinimal Γ X → MulAction.IsMinimal Γ Y) := by
  haveI : Countable D := hDc.to_subtype
  haveI : Countable (family D) := countable_family D
  have hπ : IsExtension Γ (Fine.proj D) := Fine.isExtension hD
  have hs : SingletonFibers (Fine.proj D) (Fine.lift D) := Fine.singletonFibers
  have hd : DenseRange (Fine.lift D) := CodeSpace.denseRange_lift
  have he : IsEmbedding (Fine.lift D) := Fine.isEmbedding_lift D
  refine ⟨Fine D, inferInstance, inferInstance, inferInstance, Fine.proj D, Fine.lift D, ?_,
    fun h => hs.not_isOpen_singleton he.continuous hD hd h, fun h => hπ.isFreeAction h, fun h => ?_⟩
  · refine
      { compact := inferInstance
        metrizable := inferInstance
        zeroDimensional := inferInstance
        extension := hπ
        fibers := hs
        dense := hd
        embedding := he
        systems := fun k n 𝓢 c hc => Fine.exists_clopen_solution_iff 𝓢 hc
        tutte := fun m r R e he0 hT => ?_
        hall_one_side := fun m r R A η hA hbip hη hH => ?_
        hall_both_sides := fun m r R A η hbip hη hA hB => ?_
        restrict := fun m r R => R.isUnionOfComponents_pull _ _ hs.injective }
    · exact Fine.exists_cover R R.isClopen_vert _ _
        (Presentation.exists_cover_of_tutte _ he0 hT)
    · have hu := R.isUnionOfComponents_pull he.continuous (hs.section_smul hπ) hs.injective
      refine Fine.exists_cover R hA he.continuous (hs.section_smul hπ) ?_
      obtain ⟨P, hP, _⟩ := exists_cover_of_side (hA.preimage (continuous_id.prodMap he.continuous)) _
        (Presentation.label_ne _) (Presentation.label_LS _)
        (fun p q hpq => hbip _ _ ((hu.adj_iff p q).2 hpq)) hη hH
      exact ⟨P, hP⟩
    · have hu := R.isUnionOfComponents_pull he.continuous (hs.section_smul hπ) hs.injective
      refine Fine.exists_cover R R.isClopen_vert he.continuous (hs.section_smul hπ) ?_
      have hbip' : ∀ p q, (labelGraph (R.pull he.continuous (hs.section_smul hπ)).label).Adj p q →
          (p ∈ Prod.map id (Fine.lift D) ⁻¹' A ↔ q ∉ Prod.map id (Fine.lift D) ⁻¹' A) :=
        fun p q hpq => hbip _ _ ((hu.adj_iff p q).2 hpq)
      refine Presentation.exists_cover_of_tutte (R.pull he.continuous (hs.section_smul hπ))
        (e := η / (2 + η)) (by positivity) ?_
      exact tutteMargin_of_hallOn (fun p _ q _ => hbip' p q) hη.le
        (hallOn_of_sides (fun p q hpq => (Presentation.adj_mem _ hpq).2) hbip' hA hB)
  · haveI := h
    exact hs.isMinimal hπ hd

end Theorem95

end Paper1
