import RandomFinitePartitions.Choose
import RandomFinitePartitions.Bits

/-! # §2.2. Decode all labels, with a finite list of possible neighbors -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

open scoped unitInterval

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

variable [StandardBorelSpace X] {B : Geometry E} {r : ℕ} {a : Source}
    {p : a.Ω → Kernel E} {ε : ℝ}

namespace Plan
variable (Q : Plan B a p r ε) (g : I → Draw)

def tag (w : a.Ω × I) (x : X) := (g w.2 (Q.report (w.1,x))).val

def label (w : a.Ω × I) (x : X) :=
  (Q.U.center (Q.tag g w x) x,(Q.tag g w x).1)

theorem fits (w : a.Ω × I) (x : X) : Q.U.fits (Q.tag g w x) x (Q.label g w x).1 :=
  Q.legal _ _ _ (g w.2 _).property

theorem test_label (mg : Measurable g) :
    Measurable fun z : (a.Ω × I) × X => Q.label g z.1 z.2 := by
  have m : Measurable fun z : (a.Ω × I) × X => Q.tag g z.1 z.2 :=
    draw_measurable.comp ((mg.comp measurable_fst.snd).prodMk
      (Q.test.comp (measurable_fst.fst.prodMk measurable_snd)))
  have test : Measurable fun z : C × X => Q.U.center z.1 z.2 :=
    measurable_from_prod_countable_right Q.U.center_measurable
  exact (test.comp (m.prodMk measurable_snd)).prodMk m.fst

def possible (ω : a.Ω) (x : X) :=
  ⋃ c ∈ (Q.report (ω,x)).active, B.W c.1 (Q.U.center c x)

theorem finite (ω : a.Ω) (x : X) : (Q.possible ω x).Finite :=
  (Q.report (ω,x)).active.finite_toSet.biUnion fun _ _ => B.finite _ _

theorem contains (w : a.Ω × I) (x y : X) (e : Q.label g w x = Q.label g w y) :
    y ∈ Q.possible w.1 x := by
  refine mem_iUnion₂.mpr ⟨_,(g w.2 (Q.report (w.1,x))).prop,?_⟩
  change y ∈ B.W (Q.label g w x).2 (Q.label g w x).1
  rw [e]
  exact B.symm (Q.fits _ _ _).1

def relation (mg : Measurable g) : Random E (a.Ω × I) where
  part := fun w => {
    toSetoid := Setoid.ker (Q.label g w)
    test := ((Q.test_label g mg).comp (measurable_const.prodMk measurable_fst)).eq
      ((Q.test_label g mg).comp (measurable_const.prodMk measurable_snd))
    fin := fun x => (Q.finite _ _).subset (fun y => Q.contains g w x y) }
  sub := fun w x y e => by
    obtain ⟨c,t,h⟩ := mem_iUnion₂.mp (Q.contains g w x y e)
    exact E.trans (B.sub _ _ _ (Q.legal _ _ _ t).1) (B.sub _ _ _ h)
  test := ((Q.test_label g mg).comp (measurable_fst.prodMk measurable_snd.fst)).eq
    ((Q.test_label g mg).comp (measurable_fst.prodMk measurable_snd.snd))

theorem cuts (mg : Measurable g) (ω : a.Ω) (x y : X) (w : y ∈ B.W r x) :
    {u | (ω,u) ∈ (Q.relation g mg).cut x y} ⊆
      g ⁻¹' verdict (Q.report (ω,x)) (Q.report (ω,y)) := by
  intro u no same
  have e : Q.tag g (ω,u) x = Q.tag g (ω,u) y := same
  have a := Q.fits g (ω,u) x
  rw [e] at a
  exact no (Prod.ext (Q.U.agree w a (Q.fits g (ω,u) y)) (congrArg Prod.fst e))

theorem decided (mg : Measurable g) (bits : ∀ t : Report, ∃ n, ∀ x y,
    Coins.code n x = Coins.code n y → g x t = g y t) (ω : a.Ω) (x : X) :
    ∃ n, ∀ u v, (∀ i < n, Coins.bit u i = Coins.bit v i) →
      ∀ y, ((Q.relation g mg).part (ω,u)).r x y ↔ ((Q.relation g mg).part (ω,v)).r x y := by
  choose N h using bits
  let K := insert x (Q.possible ω x)
  have ev : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, N (Q.report (ω,z)) ≤ n :=
    ((Q.finite ω x).insert x).eventually_all.mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨n,b⟩ := ev.exists
  refine ⟨n,fun u v e y => ?_⟩
  have fix (z) (k : z ∈ K) : Q.label g (ω,u) z = Q.label g (ω,v) z := by
    let t := Q.report (ω,z)
    obtain ⟨j,_,eq⟩ := Coins.prefix_code (Coins.bit v) (N t)
    have co := ((eq u).mp fun i l => e _ (l.trans_le (b z k))).trans
      ((eq v).mp fun i _ => rfl).symm
    have tagEq : Q.tag g (ω,u) z = Q.tag g (ω,v) z := congrArg Subtype.val (h t _ _ co)
    unfold label
    rw [tagEq]
  change (Q.label g (ω,u) x = Q.label g (ω,u) y) ↔ Q.label g (ω,v) x = Q.label g (ω,v) y
  by_cases m : y ∈ Q.possible ω x
  · rw [fix x (mem_insert _ _),fix y (mem_insert_of_mem _ m)]
  exact iff_of_false (fun t => m (Q.contains _ _ _ _ t)) (fun t => m (Q.contains _ _ _ _ t))

end Plan
end RandomFinitePartitions.Coupling
