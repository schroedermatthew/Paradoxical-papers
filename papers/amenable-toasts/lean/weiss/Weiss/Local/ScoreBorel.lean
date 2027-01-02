import Weiss.Local.Charts
import Weiss.Shearer

/-! # Measurability of the independent-set calculation

Test sets, graphs and evaluations may vary together. We check the
polynomial on moving finite sets by enumerating their powersets.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local
open Shearer

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] [StandardBorelSpace X]

private theorem obsEq (a b : Y → X) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {y | a y = b y} :=
  measurableSet_eq_fun ha hb

def Observed (R : X → X → Prop) (Y : Type*) [MeasurableSpace Y] : Prop :=
  ∀ a b : Y → X, Measurable a → Measurable b → MeasurableSet {y | R (a y) (b y)}

variable {R : X → X → Prop} {D K : Y → Finset X} {z r : Y → X → ℝ}

theorem measurable_P (hR : Observed R Y)
    (hD : Family Measurable D) (hz : ∀ a, Measurable a → Measurable (fun y => z y (a y))) :
    Measurable (fun y => P R (z y) (D y)) := by
  have hi (I : Y → Finset X) (hI : Family Measurable I) :
      MeasurableSet {y | Indep R (I y)} := by
    unfold Indep
    refine hI.all (p := fun y a => ∀ b ∈ I y, a ≠ b → ¬R a b) ?_
    intro a ha
    refine hI.all (p := fun y b => a y ≠ b → ¬R (a y) b) ?_
    intro b hb
    convert (obsEq a b ha hb).union (hR a b ha hb).compl using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  have hf := hD.powerset.filter (p := fun _ => Indep R) hi
  refine hf.sum (f := fun y I => ∏ x ∈ I, -z y x) ?_ ?_
  · exact fun _ _ hI hJ => hI.equal hJ obsEq
  · exact fun _ hI => hI.prod (f := fun y x => -z y x) obsEq fun a ha => (hz a ha).neg

theorem measurable_denom (hR : Observed R Y)
    (hD : Family Measurable D) (hK : Family Measurable K)
    (hz : ∀ a, Measurable a → Measurable (fun y => z y (a y)))
    (hr : ∀ a, Measurable a → Measurable (fun y => r y (a y))) :
    Measurable (fun y => denom R (D y) (K y) (z y) (r y)) := by
  have hB : Family Measurable (fun y => D y \ K y) := by
    simp_rw [sdiff_eq_filter]
    exact hD.filter (p := fun y b => b ∉ K y) fun _ hb => (hK.mem hb obsEq).compl
  have hw (a : Y → X) (ha : Measurable a) :
      Measurable (fun y => coeff R (D y) (K y) (z y) (a y) * z y (a y)) := by
    have hA := hB.filter (p := fun y b => ¬R (a y) b) fun b hb => (hR a b ha hb).compl
    exact ((measurable_P hR hA hz).div (measurable_P hR hB hz)).mul (hz a ha)
  let w (y : Y) (i : X) := coeff R (D y) (K y) (z y) i * z y i
  exact (measurable_const.sub (hK.sum (f := w) obsEq hw)).add
    (hK.sum (f := fun y i => w y i * r y i) obsEq fun a ha => (hw a ha).mul (hr a ha))

variable {G : Type*} [Group G] [MulAction G X] {T : Finset G} {n d : ℕ}

theorem adj_observed (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (S : Finset G) : Observed (FOne.Adj S : X → X → Prop) Y := by
  intro a b ha hb
  have he : {y | FOne.Adj S (a y) (b y)} = ⋃ g ∈ S, {y | g • a y = b y} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, FOne.Adj, exists_prop]
  rw [he]
  exact S.measurableSet_biUnion fun g _ => measurableSet_eq_fun ((hm g).comp ha) hb

namespace Charts
variable (C : Charts T X n d)

theorem fiber_family (i : Fin n) {a : Y → X} (ha : Measurable a) :
    Family Measurable (fun y => C.fiber i (a y)) :=
  (sites_family C.moves C.F⁻¹ ha).filter (p := fun y v => C.z v i = a y)
    fun _ hv => measurableSet_eq_fun ((C.centers i).comp hv) ha

theorem tests_family (i : Fin n) {a : Y → X} (ha : Measurable a) :
    Family Measurable (fun y => C.tests i (a y)) :=
  (C.fiber_family i ha).biUnion (f := fun _ => sites T) fun _ hv => sites_family C.moves T hv

end Charts
end Weiss.Local
