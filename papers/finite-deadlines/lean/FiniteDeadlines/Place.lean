import FiniteDeadlines.Colors

/-! §3.2. Read the ordinary group partition from one Borel origin on each
short-step component. The ordinary partition may be chosen independently at each scale. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {B : Balls G} {r : ℕ} [Countable G] [MeasurableConstSMul G X]

namespace Region.Sequence
variable [TopologicalSpace X] (s : Sequence B r X) (i : ℕ)

theorem guard_test (n) : Measurable (s.guard i n) :=
  measurable_const.and ((s.D n).borel.mem.and (Measurable.forall fun g : G =>
    measurable_const.imp ((s.D (n+1)).borel.mem.comp ((s.D n).mf.const_smul g))))

theorem piece_test : MeasurableSet (s.piece i) :=
  ((s.bColor i).mem.and (Measurable.exists (s.guard_test i))).setOf

theorem origin : ∃ f : s.piece i → X, Measurable f ∧
    (∀ x, ∃ g : G, g • f x = x.val) ∧
    ∀ x y, B.close r x.val y.val → f x = f y := by
  have hit (x : s.piece i) : ∃ n, s.guard i n x.val := x.prop.2
  let n (x : s.piece i) := Nat.find (hit x)
  have mn : Measurable n := measurable_find hit fun j =>
    ((s.guard_test i j).comp measurable_subtypeVal).setOf
  refine ⟨fun x => (s.D (n x)).f x.val,
    vary mn (f := fun j x => (s.D j).f x.val) (fun j => (s.D j).mf.comp measurable_subtypeVal),
    fun x => ?_,fun x y h => ?_⟩
  · obtain ⟨g,_,e⟩ := Balls.rev ((s.D (n x)).near x.val)
    exact ⟨g,e⟩
  have a := s.adjacent (Nat.find_spec (hit x)) y.prop.1 h
  have b := s.adjacent (Nat.find_spec (hit y)) x.prop.1 (Balls.rev h)
  have eq : n y = n x := le_antisymm (Nat.find_min' (hit y) a.1) (Nat.find_min' (hit x) b.1)
  dsimp only
  rw [eq]
  exact a.2

end Region.Sequence

variable [StandardBorelSpace X]

theorem place {Y : Set X} (b : MeasurableSet Y) (free : Free G X)
    {m d l : ℕ} (P : Setoid G) (diam : ∀ ⦃x y : G⦄, P x y → B.close m x y)
    (over : ∀ x, (cell P '' B.around r x).encard ≤ ↑(d+1))
    (le : r ≤ l) (f : Y → X) (mf : Measurable f) (inside : ∀ x, ∃ g : G, g • f x = x.val)
    (same : ∀ x y, B.close l x.val y.val → f x = f y) : AtScale B Y d r m := by
  obtain ⟨a,onto⟩ := exists_surjective_nat G
  have hit (x : Y) : ∃ j, a j • f x = x.val := by
    obtain ⟨g,e⟩ := inside x
    obtain ⟨j,rfl⟩ := onto g
    exact ⟨j,e⟩
  let n (x) := Nat.find (hit x)
  let addr (x) := a (n x)
  have eq (x) : addr x • f x = x.val := Nat.find_spec (hit x)
  have mn : Measurable n := measurable_find hit fun j =>
    measurableSet_eq_fun (mf.const_smul _) measurable_subtypeVal
  let R := Setoid.ker f ⊓ P.comap addr
  have mr : Measurable fun z : Y × Y => P (addr z.1) (addr z.2) :=
    (measurable_of_countable (fun z : ℕ × ℕ => P (a z.1) (a z.2))).comp
      ((mn.comp measurable_fst).prodMk (mn.comp measurable_snd))
  refine ⟨b,R,((mf.comp measurable_fst).eq (mf.comp measurable_snd)).and mr,?_,?_⟩
  · rintro x y ⟨(e : f x = f y),h⟩
    obtain ⟨g,hg,eg⟩ := diam (show P (addr x) (addr y) from h)
    exact ⟨g,hg,by rw [← eq x,← eq y,e,← mul_smul,show g * addr x = addr y from eg]⟩
  intro x
  refine le_trans (overlap_of_labels R _ (fun y => cell P (addr y)) _ ?_ ?_) (over (addr x))
  · intro y hy
    have e := same x y (Balls.widen le hy)
    obtain ⟨g,hg,eg⟩ := hy
    rw [← eq x,← eq y,e,← mul_smul] at eg
    exact ⟨addr y,⟨g,hg,free _ eg⟩,rfl⟩
  exact fun y hy z hz e =>
    ⟨(same x y (Balls.widen le hy)).symm.trans (same x z (Balls.widen le hz)),
      e.symm.subset (P.refl _)⟩

end FiniteDeadlines
