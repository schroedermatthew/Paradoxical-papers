import RandomFinitePartitions.Reports
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # §2.2. Borel colors for copies of centers

At height h a label centered at z can be used only by vertices of B(z,h).
Two different centers simultaneous at that height must be distinguished
only within distance h+r+h. This also gives a local Borel decoding map.
-/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

theorem colors [StandardBorelSpace X] (B : Geometry E) (n : ℕ) :
    ∃ u : X → ℕ, Measurable u ∧ ∀ x y, y ∈ B.W n x → u x = u y → x = y := by
  let D := B.listed.some
  obtain ⟨a,ma,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset (ℕ × Bool))
  let matchAt (i : ℕ) (x : X) := ∀ t : ↥(e i), a x t.val.1 = t.val.2
  have m (i) : Measurable (matchAt i) :=
    Measurable.forall fun t : ↥(e i) =>
      ((measurable_pi_apply t.val.1).comp ma).eq measurable_const
  let P (x : X) (i : ℕ) := matchAt i x ∧
    ∀ y, y ∈ B.W n x → matchAt i y → x = y
  have ex (x : X) : ∃ i, P x i := by
    have splitAt (y : X) : ∃ j, a y j = a x j → x = y := by
      by_cases q : x = y
      · exact ⟨0,fun _ => q⟩
      by_contra! h
      exact q (inj (funext fun i => (h i).1.symm))
    choose j hj using splitAt
    let F := (B.finite n x).toFinset.image fun y => (j y,a x (j y))
    obtain ⟨i,hi⟩ := he F
    refine ⟨i,fun t => ?_,fun y hy b => ?_⟩
    · obtain ⟨v,hv⟩ := t
      rw [hi] at hv
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
      rfl
    · have ok : (j y,a x (j y)) ∈ e i := by
        rw [hi]
        exact Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hy)
      exact hj y (b ⟨_,ok⟩)
  have borel (i) : MeasurableSet {x | P x i} := by
    have eq (x) : P x i ↔ matchAt i x ∧ ∀ k, D.atIndex x k ∈ B.W n x →
        matchAt i (D.atIndex x k) → x = D.atIndex x k := by
      refine and_congr_right fun _ => ⟨fun h k => h _,?_⟩
      intro h y hy
      obtain ⟨k,rfl⟩ := D.locate (B.sub n x y hy)
      exact h k hy
    simp_rw [eq]
    exact ((m i).and (Measurable.forall fun k =>
      ((B.borel n).comp (measurable_id.prodMk (D.borel k))).imp
        (((m i).comp (D.borel k)).imp (measurable_id.eq (D.borel k))))).setOf
  refine ⟨fun x => Nat.find (ex x),measurable_find ex borel,fun x y w h => ?_⟩
  apply (Nat.find_spec (ex x)).2 y w
  change Nat.find (ex x) = Nat.find (ex y) at h
  rw [h]
  exact (Nat.find_spec (ex y)).1

structure Palette (B : Geometry E) (r : ℕ) where
  paint : ℕ → X → ℕ
  test : ∀ h, Measurable (paint h)
  nearby : ∀ h x y, y ∈ B.W (h+r+h) x → paint h x = paint h y → x = y

variable (B : Geometry E) (r : ℕ)

def palette [StandardBorelSpace X] : Palette B r where
  paint h := (colors B (h+r+h)).choose
  test h := (colors B (h+r+h)).choose_spec.1
  nearby h := (colors B (h+r+h)).choose_spec.2

variable {B r}
namespace Palette
variable (U : Palette B r)

def fits (c : C) (x z : X) := z ∈ B.W c.1 x ∧ U.paint c.1 z = c.2

theorem agree {x y z w : X} {c : C} (e : y ∈ B.W r x) (a : U.fits c x z)
    (b : U.fits c y w) : z = w :=
  U.nearby c.1 z w (B.triangle (B.triangle (B.symm a.1) e) b.1) (a.2.trans b.2.symm)

variable [StandardBorelSpace X]

theorem decoder (c : C) : ∃ z : X → X, Measurable z ∧
    ∀ x y, U.fits c x y → z x = y := by
  let D := B.listed.some
  let F (i : ℕ) (x : X) := U.fits c x (D.atIndex x i)
  let P (x : X) (i : ℕ) := (∃ j, F j x) → F i x
  have ex (x) : ∃ i, P x i := by
    by_cases h : ∃ j, F j x
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun e => (h e).elim⟩
  have m (i : ℕ) : Measurable (F i) :=
    ((B.borel c.1).comp (measurable_id.prodMk (D.borel i))).and
      (((U.test c.1).comp (D.borel i)).eq measurable_const)
  refine ⟨fun x => D.atIndex x (Nat.find (ex x)),?_,?_⟩
  · exact Measurable.find (f := fun i x => D.atIndex x i) (p := fun i x => P x i)
      D.borel (fun i => ((Measurable.exists m).imp (m i)).setOf) ex
  intro x y h
  obtain ⟨j,rfl⟩ := D.locate (B.sub _ _ _ h.1)
  exact U.agree (B.self _ _) (Nat.find_spec (ex x) ⟨j,h⟩) h

def center (c : C) := (U.decoder c).choose

theorem center_measurable (c : C) : Measurable (U.center c) := (U.decoder c).choose_spec.1

theorem decoded {c : C} {x y : X} (h : U.fits c x y) : U.center c x = y :=
  (U.decoder c).choose_spec.2 _ _ h

end Palette
end RandomFinitePartitions.Coupling
