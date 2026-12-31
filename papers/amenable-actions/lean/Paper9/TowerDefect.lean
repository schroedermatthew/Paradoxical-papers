import Paper9.TowerMass
import Paper9.TowerSlots

/-! §7.2. A saturated clopen set of classes with excessive
coboundary has small mass. The estimate is uniform in the
invariant probability. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
open scoped Classical
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

def Excess (T : X → X → Prop) (A B : Set X) (e : ℝ) :=
  {x | e * (fiber T x).ncard < (qty T x A : ℝ) - qty T x B}

variable {e : ℝ}

lemma excess_clopen (t : AFTower T) (a : IsClopen A) (b : IsClopen B) :
    IsClopen (Excess T A B e) := by
  apply clopen_of_near
  intro x
  filter_upwards [near_size t x,near_qty t x a,near_qty t x b] with z r s q
  simp only [Excess,mem_ofPred_eq,r,s,q]

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma excess_stable (t : AFTower T) : Stable T (Excess T A B e) :=
  fun _ _ h => by simp only [Excess,mem_ofPred_eq,qty,fiber_eq t.equiv h]

omit [CompactSpace X] [TotallyDisconnectedSpace X] [MetricSpace X] in
lemma cut_qty (s : Stable T D) (x : X) (A : Set X) :
    qty T x (A ∩ D) = if x ∈ D then qty T x A else 0 := by
  classical
  by_cases h : x ∈ D
  · have eq : fiber T x ∩ (A ∩ D) = fiber T x ∩ A :=
      ext fun _ => ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,(s k.1).mp h⟩⟩
    simp only [qty,eq,ite_eq_left h]
  · have eq : fiber T x ∩ (A ∩ D) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ k => h ((s k.1).mpr k.2.2)
    simp [qty,eq,h]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [Nonempty X] {G : Type} [Group G] [MulAction G X]
    [ContinuousConstSMul G X]

omit [TotallyDisconnectedSpace X] in
lemma inv_restrict (t : AFTower T) (hi : Invariant R μ)
    (s : Stable T D) (d : IsClopen D) (le : ∀ ⦃x y⦄, x ∈ D → T x y → R x y) :
    Invariant T (μ.restrict D) := by
  obtain ⟨F,fin,m,cov⟩ := charts t
  apply invariant_charts t.equiv fin.countable cov
  intro h hh
  ext U u
  rw [Measure.map_apply h.continuous.measurable u,
    Measure.restrict_apply (h.continuous.measurable u),Measure.restrict_apply u]
  let V := h ⁻¹' U ∩ D
  have eq : h '' V = U ∩ D := by
    ext x
    constructor
    · rintro ⟨z,⟨p,q⟩,rfl⟩
      exact ⟨p,(s (m h hh z)).mp q⟩
    rintro ⟨p,q⟩
    obtain ⟨y,rfl⟩ := h.surjective x
    exact ⟨y,⟨p,(s (m h hh y)).mpr q⟩,rfl⟩
  rw [← eq,image_eq_range]
  exact (hi V ((h.continuous.measurable u).inter d.isOpen.measurableSet) _
    (h.continuous.measurable.comp measurable_subtypeVal) (h.injective.comp Subtype.val_injective)
    (fun x => le x.property.2 (m _ hh x))).symm

omit [TotallyDisconnectedSpace X] in
lemma inv_gtower [Countable G] (t : GTower G T) (hi : SMulInvariantMeasure G X μ) :
    Invariant T μ := by
  let f (g : G) := Homeomorph.smul (α := X) g
  apply invariant_charts t.tower.equiv (countable_range f)
  · intro x y r
    obtain ⟨g,h,_⟩ := t.local_move r
    exact ⟨_,mem_range_self g,h⟩
  · rintro _ ⟨g,rfl⟩
    ext s hs
    rw [Measure.map_apply (f g).continuous.measurable hs]
    exact measure_preimage_smul μ g s

variable [IsProbabilityMeasure μ]

omit [Nonempty X] [ContinuousConstSMul G X] in
lemma excess_bound (t : AFTower T) (a : IsClopen A) (b : IsClopen B)
    (p : 0 < e) (hi : Invariant T μ) (inv : SMulInvariantMeasure G X μ)
    (g : G) (move : ∀ x ∈ A, g • x ∈ B) {F : Finset G} (hg : g ∈ F) :
    μ.real (Excess T A B e) ≤ μ.real {x | ¬ Captures T F x} / e := by
  let D := Excess T A B e
  let M := {x | ¬ Captures T F x}
  have d : IsClopen D := excess_clopen t a b
  have s : Stable T D := excess_stable t
  have l := real_counts t hi (isClopen_univ.inter d) (a.inter d) (b.inter d) e (-1) 1
    (fun x => by
      rw [cut_qty s,cut_qty s,cut_qty s]
      by_cases hx : x ∈ D
      · have k : e * (fiber T x).ncard < (qty T x A : ℝ) - qty T x B := hx
        simp only [qty,inter_univ,ite_eq_left hx] at *
        linarith only [k]
      simp [hx])
  rw [univ_inter] at l
  have sub : A ∩ D ⊆ M ∪ (fun x => g • x) ⁻¹' (B ∩ D) := by
    intro x h
    by_cases m : Captures T F x
    · exact Or.inr ⟨move _ h.1,(s (m _ hg)).mp h.2⟩
    exact Or.inl m
  have z := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  have q : μ.real ((fun x => g • x) ⁻¹' (B ∩ D)) = μ.real (B ∩ D) :=
    congrArg ENNReal.toReal (measure_preimage_smul μ g (B ∩ D))
  rw [q] at z
  apply (le_div_iff₀ p).mpr
  change μ.real D * e ≤ μ.real M
  linarith only [l,z]

end Paper9.Tower
