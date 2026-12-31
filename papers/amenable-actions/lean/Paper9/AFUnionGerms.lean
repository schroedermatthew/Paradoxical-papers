import Paper9.AFLevelsIff
import Paper9.AFConverse
import Paper9.AFLocallyFinite

/-! §§4.3 and 11, Question 3. The germs supplied by an increasing
sequence of tower relations form a system on their whole union. -/
open Filter Topology TopologicalSpace
namespace Paper9
variable {X : Type} [TopologicalSpace X] {R : X → X → Prop}

/-- Representatives of (G1) and (G2). Equality on a neighborhood
identifies representatives of a germ, so it suffices to verify (G2)
on the representative chosen at the source. -/
structure GlobalGerms (R : X → X → Prop) where
  chart : ∀ x y, R x y → (X ≃ₜ X)
  maps : ∀ x y h, chart x y h x = y
  compose : ∀ x y z h k l, (chart x y h).trans (chart y z k) =ᶠ[𝓝 x] chart x z l
  stable : ∀ x y h, ∀ᶠ u in 𝓝 x, ∃ k : R u (chart x y h u),
    chart x y h =ᶠ[𝓝 u] chart u (chart x y h u) k

theorem IsAF.germs (a : IsAF R) : Nonempty (GlobalGerms R) := by
  obtain ⟨E,t,b,e⟩ := a
  have inc {j k : ℕ} (s : j ≤ k) : E j ≤ E k := by
    induction s with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (b _)
  have get (x y : X) (h : R x y) :
      ∃ n, ∃ f : X ≃ₜ X, f x = y ∧ ∀ u, E n u (f u) := by
    obtain ⟨n,q⟩ := (e x y).mp h
    exact ⟨n,(t n).moves _ _ q⟩
  choose i f v w using get
  refine ⟨f,v,?_,?_⟩
  · intro x y z h k l
    let n := max (i x y h) (i y z k)
    let m := max n (i x z l)
    refine (t m).compatible (inc (le_max_left n (i x z l)))
      (f x y h |>.trans (f y z k)).continuous.continuousAt
      (f x z l).continuous.continuousAt (Eventually.of_forall fun u => ?_)
      (Eventually.of_forall fun u => inc (le_max_right _ _) _ _ (w x z l u)) ?_
    · exact (t n).equiv.trans (inc (le_max_left _ _) _ _ (w x y h u))
        (inc (le_max_right _ _) _ _ (w y z k (f x y h u)))
    · simp [v]
  · intro x y h
    refine Eventually.of_forall fun u => ?_
    let p := (e u _).mpr ⟨_,w x y h u⟩
    let m := max (i x y h) (i u _ p)
    exact ⟨p,(t m).compatible (inc (le_max_left _ _))
      (f x y h).continuous.continuousAt (f u _ p).continuous.continuousAt
      (Eventually.of_forall (w x y h))
      (Eventually.of_forall fun z => inc (le_max_right _ _) _ _ (w u _ p z))
      (v u _ p).symm⟩

/-- §11, Question 3, for the orbits of a minimal homeomorphism. -/
theorem single_germs [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [TotallyDisconnectedSpace X] [PerfectSpace X] [Nonempty X]
    (hd : ∀ x, Dense {y | R x y}) (h : SingleHomeomorphism R) :
    Nonempty (GlobalGerms R) :=
  (singleHomeomorphism_isAF hd h).germs

end Paper9
