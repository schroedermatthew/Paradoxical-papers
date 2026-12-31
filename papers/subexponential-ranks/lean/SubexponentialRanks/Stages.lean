import SubexponentialRanks.Names

/-! # §§5.2–3. Countable Borel stages for the direct test -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

variable {X : Type} (R : X → X → Prop) (w : ℕ → X → ℕ)

def K : O → Set X := wellFounded_lt.fix
  (C := fun _ : O => Set X) fun i K =>
    {x | ∀ j : Iio i, ∀ q : Q, ¬ Pass (dir R q) (K j j.prop) (w q.2) x}

theorem criterion (i : O) (x : X) : x ∈ K R w i ↔
    ∀ j : Iio i, ∀ q : Q, ¬ Pass (dir R q) (K R w j) (w q.2) x := by
  conv => lhs; unfold K; rw [WellFounded.fix_eq]
  rfl

theorem decrease : Antitone (K R w) := by
  intro i j e x h
  exact (criterion R w i x).mpr fun k =>
    (criterion R w j x).mp h ⟨k,k.prop.trans_le e⟩

theorem below (i : O) (_ : i < ω₁) (x : X) (h : x ∈ K R w (i+1)) (q : Q) :
    ¬ Pass (dir R q) (K R w i) (w q.2) x :=
  (criterion R w _ x).mp h ⟨i,mem_Iio.mpr (by simp)⟩ q

variable [MeasurableSpace X] [StandardBorelSpace X] {R}
    (G : LocallyFinite R) (F : LocallyFinite (flip R)) (m : ∀ j, Measurable (w j))

include G F m in
theorem stage_borel (i : O) (e : i < ω₁) : MeasurableSet (K R w i) := by
  revert e
  refine wellFounded_lt.induction (C := fun i : O => i < ω₁ → MeasurableSet (K R w i)) i ?_
  intro i ih e
  ·
    have : Countable (Iio i) := Cardinal.countable_Iio_of_lt_omega_one e
    have eq : K R w i = {x | ∀ j : Iio i, ∀ q : Q, ¬ Pass (dir R q) (K R w j) (w q.2) x} :=
      Set.ext (criterion R w i)
    rw [eq]
    apply measurableSet_setOfPred.mpr
    apply Measurable.forall
    intro j
    apply Measurable.forall
    intro q
    have l : j.val < i := mem_Iio.mp j.prop
    have z : MeasurableSet (K R w j.val) := ih _ l (l.trans e)
    exact (measurable_pass (finite G F q) z (m q.2)).not

include G F m in
theorem strata {i : O} (e : i < ω₁) (empty : K R w i = ∅) :
    Nonempty (Layers R i.ToType) := by
  let I := Iio i
  have : Countable I := Cardinal.countable_Iio_of_lt_omega_one e
  let f (x : X) := {j : I | ∃ q : Q, Pass (dir R q) (K R w j) (w q.2) x}
  have yes (x : X) : (f x).Nonempty := by
    by_contra h
    have t : x ∈ K R w i := (criterion R w i x).mpr fun j q a => h ⟨j,q,a⟩
    rw [empty] at t
    exact t
  let b (x : X) := wellFounded_lt.min (f x) (yes x)
  have good (x) : b x ∈ f x := wellFounded_lt.min_mem _ _
  have least (x) (j : I) (t : j ∈ f x) : b x ≤ j :=
    le_of_not_gt (wellFounded_lt.not_lt_min _ t)
  have eq (j : I) : K R w j = {x | j ≤ b x} := by
    ext x
    rw [criterion,mem_ofPred_eq]
    constructor
    · intro h
      apply le_of_not_gt
      intro k
      obtain ⟨q,t⟩ := good x
      exact h ⟨(b x).val,mem_Iio.mpr k⟩ q t
    intro h a q t
    have z : (⟨a,mem_Iio.mpr ((mem_Iio.mp a.prop).trans (mem_Iio.mp j.prop))⟩ : I) ∈ f x := ⟨q,t⟩
    exact (show (⟨a,mem_Iio.mpr ((mem_Iio.mp a.prop).trans (mem_Iio.mp j.prop))⟩ : I) < j from a.prop).not_ge (le_trans h (least x _ z))
  have fiber (j : I) : MeasurableSet {x | b x = j} := by
    have u : {x | b x = j} = K R w j \ ⋃ k : I, ⋃ _ : j < k, K R w k := by
      ext x
      simp only [mem_ofPred_eq,Set.mem_sdiff,mem_iUnion,eq]
      exact ⟨fun t => ⟨t.ge,fun ⟨k,h,l⟩ => h.not_ge (l.trans t.le)⟩,
        fun ⟨l,h⟩ => le_antisymm (le_of_not_gt fun z => h ⟨_,z,le_rfl⟩) l⟩
    rw [u]
    exact (stage_borel w G F m _ ((mem_Iio.mp j.prop).trans e)).diff (MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => stage_borel w G F m _ ((mem_Iio.mp k.prop).trans e))
  let ok (q : Q) (x) := Pass (dir R q) (K R w (b x)) (w q.2) x
  have borel (q) : Measurable (ok q) := by
    have u : ok q = fun x => ∃ j : I, b x = j ∧ Pass (dir R q) (K R w j) (w q.2) x := by
      funext x
      simp [ok]
    rw [u]
    exact Measurable.exists fun j => (fiber j).mem.and
      (measurable_pass (finite G F q) (stage_borel w G F m _ ((mem_Iio.mp j.prop).trans e)) (m _))
  let d : I ≃o i.ToType := Ordinal.ToType.mk
  have transport (x y) (q : Q) (a : dir R q x y) (l : d (b x) ≤ d (b y)) (h : ok q x) :
      d (b y) = d (b x) ∧ ok q y := by
    have hx : x ∈ K R w (b x) := by rw [eq,mem_ofPred_eq]
    have t := test_edge (finite G F q) a hx h
    have u := le_antisymm (least y (b x) ⟨q,t⟩) (d.le_iff_le.mp l)
    exact ⟨congrArg d u,by unfold ok; rw [u]; exact t⟩
  refine ⟨fun x => d (b x),?_,w,m,fun c j => ok (c,j),fun c j => borel _,?_,
    fun x y j => transport x y (true,j),fun x y j => transport y x (false,j),?_⟩
  · intro j
    obtain ⟨k,rfl⟩ := d.surjective j
    simpa only [d.injective.eq_iff] using fiber k
  · intro x
    obtain ⟨q,t⟩ := good x
    exact ⟨q.1,q.2,t⟩
  intro c j x h
  have a : {y | d (b x) ≤ d (b y)} = K R w (b x) := by rw [eq]; simp only [d.le_iff_le]
  rw [a]
  exact h

end Removal
end SubexponentialRanks
