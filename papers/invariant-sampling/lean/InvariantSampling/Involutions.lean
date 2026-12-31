import InvariantSampling.Sides
import InvariantSampling.MenusBasic

/-! §3. A Borel list of involutions and a compatible Polish topology. -/
noncomputable section
open MeasurableSpace Set MeasureTheory TopologicalSpace
open scoped Classical
namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- Interchange the endpoints of the edges on which two given maps
are inverse and a given bit separates the endpoints in the prescribed order. -/
theorem Enumeration.involutions [StandardBorelSpace X] (a : Enumeration E) :
    ∃ b : Enumeration E, (∀ x, b.T 0 x = x) ∧ ∀ n, Function.Involutive (b.T n) := by
  let D := ℕ × ℕ × ℕ × Bool
  let f (d : D) := a.T d.1
  let g (d : D) := a.T d.2.1
  let P (d : D) (x : X) := mapNatBool X x d.2.2.1 = d.2.2.2
  have mp (d) : Measurable (P d) :=
    ((measurable_pi_apply _).comp (measurable_mapNatBool X)).eq measurable_const
  let A (d : D) (x : X) := P d x ∧ ¬ P d (f d x) ∧ g d (f d x) = x
  let B (d : D) (x : X) := ¬ P d x ∧ P d (g d x) ∧ f d (g d x) = x
  let T (d : D) (x : X) := if A d x then f d x else if B d x then g d x else x
  have mt (d) : Measurable (T d) := by
    have mf : Measurable (f d) := a.meas _
    have mg : Measurable (g d) := a.meas _
    have ma : Measurable (A d) := (mp d).and (((mp d).comp mf).not.and
      ((mg.comp mf).eq measurable_id))
    have mb : Measurable (B d) := (mp d).not.and (((mp d).comp mg).and
      ((mf.comp mg).eq measurable_id))
    exact Measurable.ite ma.setOf mf (Measurable.ite mb.setOf mg measurable_id)
  have tt (d) : Function.Involutive (T d) := by
    intro x
    by_cases h : A d x
    · have na : ¬ A d (f d x) := fun H => h.2.1 H.1
      have hb : B d (f d x) := ⟨h.2.1,by rw [h.2.2]; exact ⟨h.1,rfl⟩⟩
      simp only [T, ite_eq_left h, ite_eq_right na, ite_eq_left hb, h.2.2]
    by_cases k : B d x
    · have ha : A d (g d x) := ⟨k.2.1,by rw [k.2.2]; exact ⟨k.1,rfl⟩⟩
      simp only [T, ite_eq_right h, ite_eq_left k, ite_eq_left ha, k.2.2]
    simp only [T, ite_eq_right h, ite_eq_right k]
  obtain ⟨u,hu⟩ := exists_surjective_nat D
  let S : ℕ → X → X
    | 0 => id
    | n+1 => T (u n)
  refine ⟨⟨S,?_,?_⟩,fun _ => rfl,?_⟩
  · rintro (_|n)
    · exact measurable_id
    · exact mt _
  · intro x y
    constructor
    · intro h
      by_cases eq : x = y
      · exact ⟨0,eq⟩
      obtain ⟨i,hi⟩ := (a.covers _ _).mp h
      obtain ⟨j,hj⟩ := (a.covers _ _).mp (E.symm h)
      have : ∃ k, mapNatBool X y k ≠ mapNatBool X x k := by
        by_contra! H
        exact eq (injective_mapNatBool X (funext H)).symm
      obtain ⟨k,hk⟩ := this
      let d : D := (i,j,k,mapNatBool X x k)
      obtain ⟨n,hn⟩ := hu d
      have ha : A d x := ⟨rfl,by
        change ¬ P d (a.T i x) ∧ a.T j (a.T i x) = x
        rw [hi]
        exact ⟨hk,hj⟩⟩
      refine ⟨n+1,?_⟩
      change T (u n) x = y
      rw [hn,show T d x = f d x from ite_eq_left ha]
      exact hi
    · rintro ⟨(_|n),rfl⟩
      · exact E.refl x
      change E.r x (T (u n) x)
      unfold T
      split
      · exact (a.covers _ _).mpr ⟨_,rfl⟩
      split
      · exact (a.covers _ _).mpr ⟨_,rfl⟩
      exact E.refl x
  · rintro (_|n)
    · exact fun _ => rfl
    · exact tt _

end InvariantSampling
