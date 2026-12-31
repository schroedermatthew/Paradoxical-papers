import Paper9.GermDefs

/-! Lemma 5(a). Separate the entire finite class and move the
separation to a common neighborhood by continuity. -/

open Set Filter Topology
open scoped Classical
namespace Paper9.Germ

theorem Tame.open_card {X : Type} [TopologicalSpace X] [T2Space X] (E : Tame X) (k : ℕ) :
    IsOpen {x | k ≤ {y | E.r x y}.ncard} := by
  apply isOpen_iff_eventually.mpr
  intro x hx
  let J := {y | E.r x y}
  let : Finite (↥J) := (E.fin x).to_subtype
  choose f e m using fun y : J => E.move x y.val y.property
  obtain ⟨U,hU,d⟩ := (E.fin x).t2_separation
  have loc : ∀ᶠ z in 𝓝 x, ∀ y : J, f y z ∈ U y.val := by
    refine eventually_all.mpr fun y => (f y).continuous.continuousAt.eventually
      (((hU y.val).2.mem_nhds ?_) : U y.val ∈ 𝓝 (f y x))
    rw [e]
    exact (hU y.val).1
  filter_upwards [loc] with z hz
  let g (y : X) := if h : y ∈ J then f ⟨y,h⟩ z else z
  have eq (y : X) (hy : y ∈ J) : g y = f ⟨y,hy⟩ z := by simp [g,hy]
  have bound : J.ncard ≤ {w | E.r z w}.ncard := by
    apply ncard_le_ncard_of_injOn g _ _ (E.fin z)
    · intro y hy
      rw [eq y hy]
      exact m _ z
    · intro a ha b hb same
      rw [eq a ha,eq b hb] at same
      by_contra ne
      exact disjoint_left.mp (d ha hb ne) (hz ⟨a,ha⟩) (by rw [same]; exact hz ⟨b,hb⟩)
  exact le_trans (show k ≤ J.ncard from hx) bound

end Paper9.Germ
