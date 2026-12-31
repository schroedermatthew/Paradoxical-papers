import Paper9.AFRun

/-! The limit is a homeomorphism. At q continuity is controlled by
the image of a whole cut set, elsewhere by a single frozen chart. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}

variable {b : Base R} {q : X}

def Limit (r : Run b q) (f : X → X) := ∀ x, ∃ n, ∀ m ≥ n, (r.s m).T x = f x

namespace Limit
variable {r : Run b q} {f : X → X} (h : Limit r f)

include h

theorem point : f q = r.p := by
  obtain ⟨n,e⟩ := h q
  exact (e n le_rfl).symm.trans (r.point n)

theorem frozen {n x} (hx : x ∉ (r.s n).free) : f x = (r.s n).T x := by
  obtain ⟨i,e⟩ := h x
  exact (e (max i n) (le_max_left _ _)).symm.trans (r.stable (le_max_right _ _) x hx).1

theorem move (x) : R x (f x) := by
  obtain ⟨n,e⟩ := h x
  rw [← e n le_rfl]
  exact (b.union _ _).mpr ⟨_,(r.s n).move x⟩

theorem inj : Function.Injective f := by
  intro x y e
  obtain ⟨i,ei⟩ := h x
  obtain ⟨j,ej⟩ := h y
  exact (r.s (max i j)).T.injective
    ((ei _ (le_max_left _ _)).trans (e.trans (ej _ (le_max_right _ _)).symm))

variable [T2Space X]

theorem surj : Function.Surjective f := by
  intro y
  by_cases e : y = r.p
  · exact ⟨q,h.point.trans e.symm⟩
  obtain ⟨n,sub⟩ := r.target {y}ᶜ isClosed_singleton.isOpen_compl (Ne.symm e)
  obtain ⟨x,hx⟩ := (r.s n).T.surjective y
  have hn : x ∉ (r.s n).free := fun h' => sub h' hx
  exact ⟨x,(h.frozen hn).trans hx⟩

theorem cont : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases e : x = q
  · subst x
    change Tendsto f _ (𝓝 (f q))
    rw [h.point,tendsto_nhds]
    intro V o hp
    obtain ⟨n,sub⟩ := r.target V o hp
    apply mem_of_superset ((r.s n).cl.2.mem_nhds (show q ∈ (r.s n).free from .inl (r.s n).point))
    intro z hz
    obtain ⟨w,hw⟩ := (r.s n).T.surjective (f z)
    have weak : w ∈ (r.s n).free := by
      by_contra hn
      have eq := h.inj ((h.frozen hn).trans hw)
      exact hn (eq.symm ▸ hz)
    change f z ∈ V
    rw [← hw]; exact sub weak
  · obtain ⟨n,hn⟩ := r.expires x e
    apply (r.s n).T.continuous.continuousAt.congr_of_eventuallyEq
    filter_upwards [(r.s n).cl.1.isOpen_compl.mem_nhds hn] with y hy using h.frozen hy

end Limit

theorem Run.homeo [T2Space X] [CompactSpace X] (r : Run b q) :
    ∃ T : X ≃ₜ X, Limit r T := by
  obtain ⟨f,h⟩ := r.limit
  have lim : Limit r f := h
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨lim.inj,lim.surj⟩) lim.cont,lim⟩

end Paper9.AF
