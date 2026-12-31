import RandomFinitePartitions.Partition

/-! # §2.3. Jointly Borel representatives and their probability rows -/

open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
noncomputable section
namespace RandomFinitePartitions
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

structure Kernel (E : Setoid X) where
  p : X → X → ℝ
  test : Measurable fun z : X × X => p z.1 z.2
  pos : ∀ x y, 0 ≤ p x y
  total : ∀ x, HasSum (p x) 1
  sub : ∀ x y, ¬ E.r x y → p x y = 0

def Kernel.defect (p : Kernel E) (x y : X) := ∑' z, |p.p x z - p.p y z|

theorem Kernel.summable (p : Kernel E) (x y : X) :
    Summable fun z => |p.p x z - p.p y z| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun z => abs_sub_le_iff.mpr ⟨by linarith [p.pos y z],by linarith [p.pos x z]⟩)
    ((p.total x).summable.add (p.total y).summable)

/-- The fixed Borel order chooses the same point throughout each finite cell. -/
theorem representative [StandardBorelSpace X] (D : Listing E) (J : Random E Ω) :
    ∃ f : Ω × X → X, Measurable f ∧ (∀ ω x, (J.part ω).r x (f (ω,x))) ∧
      ∀ ω x y, (J.part ω).r x y → f (ω,x) = f (ω,y) := by
  obtain ⟨a,ha⟩ := MeasureTheory.exists_measurableEmbedding_real X
  let z (i : ℕ) (s : Ω × X) := D.atIndex s.2 i
  let P (i : ℕ) (s : Ω × X) := (J.part s.1).r s.2 (z i s) ∧
    ∀ j, (J.part s.1).r s.2 (z j s) → a (z i s) ≤ a (z j s)
  have ex (s : Ω × X) : ∃ i, P i s := by
    let A := ((J.part s.1).fin s.2).toFinset
    have mem (y) : y ∈ A ↔ (J.part s.1).r s.2 y := Set.Finite.mem_toFinset _
    obtain ⟨y,hy,min⟩ := A.exists_min_image a ⟨s.2,(mem _).mpr ((J.part s.1).refl _)⟩
    obtain ⟨i,hi⟩ := D.locate (J.sub _ _ _ ((mem y).mp hy))
    exact ⟨i,by unfold P z; rw [hi]; exact ⟨(mem _).mp hy,fun j h => min _ ((mem _).mpr h)⟩⟩
  have mz (i) : Measurable (z i) := (D.borel i).comp measurable_snd
  have ok (i) : Measurable fun s : Ω × X => (J.part s.1).r s.2 (z i s) :=
    J.test.comp (measurable_fst.prodMk (measurable_snd.prodMk (mz i)))
  have mp (i) : MeasurableSet {s | P i s} :=
    ((ok i).and (Measurable.forall fun j => (ok j).imp
      (measurableSet_le (ha.measurable.comp (mz i)) (ha.measurable.comp (mz j))).mem)).setOf
  let f s := z (Nat.find (ex s)) s
  have hit (ω x) : (J.part ω).r x (f (ω,x)) := (Nat.find_spec (ex (ω,x))).1
  have least (ω x y) (rel : (J.part ω).r x y) : a (f (ω,x)) ≤ a y := by
    obtain ⟨j,rfl⟩ := D.locate (J.sub _ _ _ rel)
    exact (Nat.find_spec (ex (ω,x))).2 j rel
  refine ⟨f,Measurable.find (f := z) (p := P) mz mp ex,hit,?_⟩
  intro ω x y rel
  exact ha.injective (le_antisymm (least ω x _ ((J.part ω).trans rel (hit _ _)))
    (least ω y _ ((J.part ω).trans ((J.part ω).symm rel) (hit _ _))))

/-- The law of a countably valued measurable map, including a restriction
of the outcomes to a Borel event. -/
theorem law_mass [MeasurableEq X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (mf : Measurable f) (count : (range f).Countable)
    (T : Set Ω) (mt : MeasurableSet T) :
    HasSum (fun z => μ.real {ω | f ω = z ∧ ω ∈ T}) (μ.real T) := by
  let A (z : X) := {ω | f ω = z ∧ ω ∈ T}
  let : Countable (range f) := count
  have s : Function.support (fun z => μ (A z)) ⊆ range f := by
    intro z h
    by_contra n
    exact h (by change μ (A z) = 0; rw [show A z = ∅ from eq_empty_of_forall_notMem
      (fun ω t => n ⟨ω,t.1⟩),measure_empty])
  have e : (∑' z, μ (A z)) = μ T := by
    rw [← tsum_subtype_eq_of_support_subset s, ← measure_iUnion]
    · congr 1
      ext ω
      exact ⟨fun h => (mem_iUnion.mp h).choose_spec.2,fun h =>
        mem_iUnion.mpr ⟨⟨f ω,mem_range_self _⟩,rfl,h⟩⟩
    · exact fun i j ne => Set.disjoint_left.mpr fun ω a b =>
        ne (Subtype.ext (a.1.symm.trans b.1))
    · exact fun i => (measurableSet_eq_fun mf measurable_const).inter mt
  have sm := ENNReal.summable_toReal (f := fun z => μ (A z)) (e ▸ measure_ne_top μ T)
  have ts := congrArg ENNReal.toReal e
  rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)] at ts
  exact (ts ▸ sm.hasSum : HasSum (fun z => (μ (A z)).toReal) (μ T).toReal)



/-- Equation (6). The bound is valid at every pair, with no independence
assumption. Off the separation event both point masses coincide. -/
theorem law_kernel_supported [StandardBorelSpace X] (D : Listing E) (J : Random E Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ p : Kernel E, (∀ x z, (∀ ω, ¬ (J.part ω).r x z) → p.p x z = 0) ∧
      ∀ x y, p.defect x y ≤ 2 * J.sep μ x y := by
  obtain ⟨f,mf,hit,same⟩ := representative D J
  let g (x : X) (ω : Ω) := f (ω,x)
  have mg (x) : Measurable (g x) := mf.comp (measurable_id.prodMk measurable_const)
  have count (x) : (range (g x)).Countable := by
    apply (countable_range (D.atIndex x)).mono
    rw [D.range_eq]
    exact range_subset_iff.mpr fun ω => J.sub _ _ _ (hit ω x)
  let A (x z : X) := {ω | g x ω = z}
  let p : Kernel E := {
    p := fun x z => μ.real (A x z)
    pos := fun _ _ => measureReal_nonneg
    test := by
      have e : MeasurableSet {s : Ω × X × X | f (s.1,s.2.1) = s.2.2} :=
        measurableSet_eq_fun (mf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
          (measurable_snd.comp measurable_snd)
      exact (measurable_measure_prodMk_right (μ := μ) e).ennreal_toReal
    total := fun x => by
      simpa [A] using law_mass μ (g x) (mg x) (count x) univ MeasurableSet.univ
    sub := fun x z ne => by
      have h : A x z = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ω (rfl : g x ω = z)
        exact ne (J.sub _ _ _ (hit ω x))
      simp [h] }
  refine ⟨p,?_,?_⟩
  · intro x z no
    have e : A x z = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω (rfl : g x ω = z)
      exact no ω (hit ω x)
    change μ.real (A x z) = 0
    rw [e,measureReal_empty]
  intro x y
  let T := J.cut x y
  let q (v z : X) := μ.real (A v z ∩ T)
  have mass (v) : HasSum (q v) (μ.real T) :=
    law_mass μ (g v) (mg v) (count v) T (J.cut_measurable _ _)
  have rem (z : X) : A x z \ T = A y z \ T := by
    ext ω
    by_cases a : ω ∈ T
    · simp [a]
    have r : g x ω = g y ω := same ω x y (not_not.mp a)
    simp [A,r]
  have split (v z : X) : p.p v z = μ.real (A v z \ T) + q v z := by
    have m : MeasurableSet (A v z ∩ T) :=
      (measurableSet_eq_fun (mg v) measurable_const).inter (J.cut_measurable _ _)
    rw [show p.p v z = μ.real (A v z) from rfl]
    unfold q
    rw [← measureReal_union (μ := μ) (s₁ := A v z \ T) (s₂ := A v z ∩ T)
      (Set.disjoint_left.mpr (fun _ a b => a.2 b.2)) m]
    congr 1
    ext ω
    simp only [mem_union,Set.mem_sdiff,mem_inter_iff]
    tauto
  have e (z) : |p.p x z - p.p y z| ≤ q x z + q y z := by
    rw [split,split,rem]
    have a : 0 ≤ q x z := measureReal_nonneg
    have b : 0 ≤ q y z := measureReal_nonneg
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have t := (mass x).add (mass y)
  refine ((p.summable x y).tsum_le_tsum e t.summable).trans ?_
  rw [t.tsum_eq,two_mul]
  exact le_rfl

theorem law_kernel [StandardBorelSpace X] (D : Listing E) (J : Random E Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ p : Kernel E, ∀ x y, p.defect x y ≤ 2 * J.sep μ x y := by
  obtain ⟨p,_,h⟩ := law_kernel_supported D J μ
  exact ⟨p,h⟩

end RandomFinitePartitions
