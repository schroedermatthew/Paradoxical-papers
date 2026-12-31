import Paper3.ColorGraph
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Regular

/-!
# Paper 11: Cantor spaces

The spaces of the paper are compact, metrizable and zero-dimensional. In Lean these assumptions are written as compact, Hausdorff, second
countable and totally disconnected. A Cantor space is such a space that is nonempty and has no isolated points.
-/

namespace Paper11

open Set TopologicalSpace Paper3

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem _root_.Paper3.IsCantor.t2 (h : IsCantor X) : T2Space X := by
  have := h.metrizable
  infer_instance

theorem _root_.Paper3.IsCantor.secondCountable (h : IsCantor X) : SecondCountableTopology X := by
  have := h.metrizable
  have := h.compact
  let : MetricSpace X := metrizableSpaceMetric X
  infer_instance

theorem _root_.Paper3.IsCantor.totallyDisconnected (h : IsCantor X) : TotallyDisconnectedSpace X := by
  have := h.t2
  have : ZeroDimensionalSpace X := ZeroDimensionalSpace.of_isTopologicalBasis (fun _ hs => hs) h.clopenBasis
  infer_instance

theorem isCantor_of [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] (hne : Nonempty X)
    (h : ∀ x : X, ¬IsOpen ({x} : Set X)) : IsCantor X :=
  ⟨hne, inferInstance, inferInstance, isTopologicalBasis_isClopen, h⟩

/-- A product has no isolated points if one factor has none. -/
theorem not_isOpen_prod_left (h : ∀ x : X, ¬IsOpen ({x} : Set X)) (p : X × Y) : ¬IsOpen ({p} : Set (X × Y)) := fun hp => by
  have h1 := isOpenMap_fst _ hp
  rw [image_singleton] at h1
  exact h p.1 h1

theorem not_isOpen_prod_right (h : ∀ y : Y, ¬IsOpen ({y} : Set Y)) (p : X × Y) : ¬IsOpen ({p} : Set (X × Y)) := fun hp => by
  have h1 := isOpenMap_snd _ hp
  rw [image_singleton] at h1
  exact h p.2 h1

theorem _root_.Paper3.IsCantor.prod (h : IsCantor X) (h' : IsCantor Y) : IsCantor (X × Y) := by
  have := h.compact; have := h.t2; have := h.secondCountable; have := h.totallyDisconnected
  have := h'.compact; have := h'.t2; have := h'.secondCountable; have := h'.totallyDisconnected
  have := h.nonempty; have := h'.nonempty
  exact isCantor_of inferInstance (not_isOpen_prod_left h.noIsolated)

/-- A homeomorphism whose orbits meet every nonempty open set has no periodic points, if the space has no isolated points. -/
theorem no_periodic_point [T1Space X] (h : ∀ x : X, ¬IsOpen ({x} : Set X)) (f : X ≃ₜ X)
    (hmin : ∀ C : Set X, IsClosed C → C.Nonempty → (∀ x ∈ C, f x ∈ C) → (∀ x ∈ C, f.symm x ∈ C) → C = univ) {x : X} {n : ℕ} (hn : 0 < n) :
    f^[n] x ≠ x := fun e => by
  -- the finite orbit would be the whole space
  let C : Set X := (fun k => f^[k] x) '' (Set.Iio n)
  have hC : C.Finite := (Set.finite_Iio n).image _
  have h1 : C = univ := by
    refine hmin C hC.isClosed ⟨x, 0, hn, rfl⟩ ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge (k + 1) n with h2 | h2
      · exact ⟨k + 1, h2, Function.iterate_succ_apply' f k x⟩
      · have h3 : k + 1 = n := le_antisymm hk h2
        refine ⟨0, hn, ?_⟩
        have h4 : f (f^[k] x) = x := by
          rw [← Function.iterate_succ_apply' f k x]
          change f^[k + 1] x = x
          rw [h3, e]
        exact h4.symm
    · rintro _ ⟨k, hk, rfl⟩
      rcases k with _ | k
      · refine ⟨n - 1, Nat.sub_lt hn one_pos, ?_⟩
        change f^[n - 1] x = f.symm x
        rw [Homeomorph.eq_symm_apply, ← Function.iterate_succ_apply' f (n - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, e]
      · refine ⟨k, Nat.lt_of_succ_lt hk, ?_⟩
        change f^[k] x = f.symm (f^[k + 1] x)
        rw [Function.iterate_succ_apply', f.symm_apply_apply]
  have h2 : Finite X := Set.finite_univ_iff.1 (h1 ▸ hC)
  exact h x (isOpen_discrete _)

end Paper11
