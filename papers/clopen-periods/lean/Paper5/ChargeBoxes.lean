import Paper5.ChargeSlices

/-!
# Clopen box partitions (Lemma 3)

Use the finitely many distinct sections in each relevant coordinate as a
clopen partition of that factor. Intersections give common refinements.
A permutation preserving the value of each box preserves every clopen sum.
-/

noncomputable section

namespace Paper5.ProductCharge
open scoped Classical
open Function Topology TopologicalSpace ClopenCharge

variable {T : Type*} {X : T → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, CompactSpace (X i)] {Γ Δ R : Type*} [CommRing R] [Group Γ] [Group Δ]
  [∀ i, MulAction Δ (X i)] [∀ i, ContinuousConstSMul Δ (X i)]

abbrev Test (X : T → Type*) [∀ i, TopologicalSpace (X i)] (R : Type*) :=
  LocallyConstant (∀ i, X i) R

omit [CommRing R] in
theorem finite_support (f : Test X R) : ∃ s : Finset T,
    ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y := by
  choose I U hU hs using fun x =>
    isOpen_pi_iff.mp (f.isLocallyConstant.isClopen_fiber (f x)).isOpen x rfl
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => (I x : Set T).pi (U x)) fun x _ =>
      set_pi_mem_nhds (I x).finite_toSet fun i hi =>
        (hU x i hi).1.mem_nhds (hU x i hi).2
  refine ⟨t.biUnion I, fun x y hxy => ?_⟩
  obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hy : y ∈ (I z : Set T).pi (U z) := by
    intro i hi
    rw [← hxy i (Finset.mem_biUnion.mpr ⟨z, hz, hi⟩)]
    exact hx i hi
  exact (show f x = f z from hs z hx).trans (show f y = f z from hs z hy).symm

universe u v
variable {I : Type u} {Y : I → Type v} [∀ i, TopologicalSpace (Y i)]

/-- Outside the finite support the sides are implicitly the whole factor. -/
structure Box (Y : I → Type v) [∀ i, TopologicalSpace (Y i)] where
  support : Finset I
  side : ∀ i, Clopens (Y i)

def Box.region (B : Box Y) : Clopens (∀ i, Y i) :=
  ⟨⋂ i ∈ B.support, (fun x : ∀ j, Y j => x i) ⁻¹' (B.side i : Set (Y i)),
    isClopen_biInter_finset fun i _ => (B.side i).isClopen.preimage (continuous_apply i)⟩

theorem Box.mem (B : Box Y) (x : ∀ i, Y i) :
    x ∈ B.region ↔ ∀ i ∈ B.support, x i ∈ B.side i := by
  simp [region]

def Box.inter (B C : Box Y) : Box Y :=
  ⟨B.support ∪ C.support, fun i =>
    (if i ∈ B.support then B.side i else ⊤) ⊓ (if i ∈ C.support then C.side i else ⊤)⟩

theorem Box.mem_inter (B C : Box Y) (x : ∀ i, Y i) :
    x ∈ (B.inter C).region ↔ x ∈ B.region ∧ x ∈ C.region := by
  rw [mem, mem, mem]
  change (∀ i ∈ B.support ∪ C.support, x i ∈ (if i ∈ B.support then B.side i else ⊤) ∧
    x i ∈ (if i ∈ C.support then C.side i else ⊤)) ↔ _
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [ite_eq_left hi] using (h i (Finset.mem_union_left _ hi)).1
    · intro i hi
      simpa only [ite_eq_left hi] using (h i (Finset.mem_union_right _ hi)).2
  · rintro ⟨h, e⟩ i _
    exact ⟨by split; exact h i ‹_›; trivial, by split; exact e i ‹_›; trivial⟩

/-- The index type can be empty. A refinement can have empty boxes too. -/
structure Partitions (W : Clopens (∀ i, Y i)) {ι : Type*} (B : ι → Box Y) : Prop where
  cover : ∀ x, x ∈ W ↔ ∃ a, x ∈ (B a).region
  unique : ∀ x a b, x ∈ (B a).region → x ∈ (B b).region → a = b

variable {W : Clopens (∀ i, Y i)} {ι κ : Type*} {B : ι → Box Y} {C : κ → Box Y}

/-- Common refinement by intersecting the two sets of sides in each factor. -/
theorem Partitions.common (h : Partitions W B) (k : Partitions W C) :
    Partitions W (fun p : ι × κ => (B p.1).inter (C p.2)) := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (h.cover x).mp hx
      obtain ⟨b, hb⟩ := (k.cover x).mp hx
      exact ⟨(a,b), (Box.mem_inter _ _ _).mpr ⟨ha,hb⟩⟩
    · rintro ⟨⟨a,b⟩,hab⟩
      exact (h.cover x).mpr ⟨a, ((Box.mem_inter _ _ _).mp hab).1⟩
  · rintro x ⟨a,b⟩ ⟨c,d⟩ hab hcd
    obtain ⟨ha,hb⟩ := (Box.mem_inter _ _ _).mp hab
    obtain ⟨hc,hd⟩ := (Box.mem_inter _ _ _).mp hcd
    exact Prod.ext (h.unique x a c ha hc) (k.unique x b d hb hd)

variable [∀ i, CompactSpace (Y i)]

/-- Two values in a coordinate get the same label if swapping them never
changes membership in the clopen set, whatever the other coordinates are. -/
def sectionCode (W : Clopens (∀ i, Y i)) (i : I) :
    LocallyConstant (Y i) (Test Y ℤ) :=
  slices ((asLocal (charFn W)).comap
    ⟨fun p : Y i × (∀ j, Y j) => update p.2 i p.1, continuous_snd.update i continuous_fst⟩)

/-- A finite clopen grid cuts out every clopen set in the product. -/
theorem partition_exists (W : Clopens (∀ i, Y i)) :
    ∃ (ι : Type (max u v)) (_ : Fintype ι) (B : ι → Box Y), Partitions W B := by
  let f := asLocal (charFn W)
  obtain ⟨s, hs⟩ := finite_support f
  let Q := ∀ i : s, ↥(values (sectionCode W i.1))
  let code (x : ∀ i, Y i) : Q := fun i =>
    ⟨sectionCode W i.1 (x i.1), mem_values.mpr ⟨x i.1,rfl⟩⟩
  have agree (x y : ∀ i, Y i) (h : code x = code y) : f x = f y := by
    have step (t : Finset I) (ht : t ⊆ s) : f (t.piecewise x y) = f y := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.piecewise_empty]
      | @insert i t hi ih =>
        rw [Finset.piecewise_insert, ← ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)]
        have he := congrArg Subtype.val (congrFun h ⟨i, ht (Finset.mem_insert_self _ _)⟩)
        have hv := LocallyConstant.congr_fun he (t.piecewise x y)
        change f (update (t.piecewise x y) i (x i)) = f (update (t.piecewise x y) i (y i)) at hv
        rw [← t.piecewise_eq_of_notMem x y hi, update_eq_self] at hv
        exact hv
    exact (hs x (s.piecewise x y) fun i hi => (s.piecewise_eq_of_mem x y hi).symm).trans
      (step s (Finset.Subset.refl _))
  let A := {q : Q // ∃ y ∈ W, code y = q}
  let grid (q : A) : Box Y := ⟨s, fun i =>
    if hi : i ∈ s then cell (sectionCode W i) (q.1 ⟨i,hi⟩).1 else ⊤⟩
  have mem (x : ∀ i, Y i) (q : A) : x ∈ (grid q).region ↔ code x = q.1 := by
    rw [Box.mem]
    constructor
    · intro h
      funext i
      apply Subtype.ext
      have t := h i.1 i.2
      simp only [grid, dite_eq_left i.2] at t
      exact t
    · intro h i hi
      simp only [grid, dite_eq_left hi]
      exact congrArg Subtype.val (congrFun h ⟨i,hi⟩)
  refine ⟨A, inferInstance, grid, ?_, ?_⟩
  · intro x
    constructor
    · exact fun hx => ⟨⟨code x, x, hx, rfl⟩, (mem _ _).mpr rfl⟩
    · rintro ⟨q,hq⟩
      obtain ⟨y,hy,e⟩ := q.property
      have eq : charFn W x = charFn W y := agree x y (((mem x q).mp hq).trans e.symm)
      by_contra hn
      simp [charFn_apply, hy, hn] at eq
  · intro x a b ha hb
    exact Subtype.ext (((mem x a).mp ha).symm.trans ((mem x b).mp hb))

omit [∀ i, CompactSpace (Y i)] in
theorem Partitions.sum_char [Fintype ι] (p : Partitions W B) :
    charFn W = ∑ a, charFn (B a).region := by
  ext x
  rw [sum_apply, charFn_apply]
  by_cases hx : x ∈ W
  · obtain ⟨a,ha⟩ := (p.cover x).mp hx
    rw [ite_eq_left hx, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [charFn_apply, ite_eq_left ha]
    · intro b _ hb
      rw [charFn_apply, ite_eq_right (fun e => hb (p.unique x b a e ha))]
  · rw [ite_eq_right hx]
    exact (Finset.sum_eq_zero fun a _ => (charFn_apply _ _).trans
      (ite_eq_right (fun h => hx ((p.cover x).mpr ⟨a,h⟩)))).symm

variable [∀ i, MulAction Δ (Y i)] [∀ i, ContinuousConstSMul Δ (Y i)]
  (μ : ∀ i, Charge Δ (Y i) R)

/-- An extra side equal to the whole factor contributes the unit. -/
def Box.weight (B : Box Y) : R := ∏ i ∈ B.support, (μ i).toClopen.val (B.side i)

def inverseImage (e : (∀ i, Y i) ≃ₜ (∀ i, Y i)) (W : Clopens (∀ i, Y i)) :
    Clopens (∀ i, Y i) := ⟨e ⁻¹' (W : Set _), W.isClopen.preimage e.continuous⟩

end Paper5.ProductCharge
