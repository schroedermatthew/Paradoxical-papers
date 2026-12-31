import Paper9.GermLevels
import Paper9.GermPieces

/-! Correct the coordinates separately on each level. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable {v : Set X} {J : Type}

namespace Levels
variable (L : Levels E u v J)

theorem coordinates [T2Space X] [LocallyCompactSpace X] [E.Proper] (b : J → H X)
    (hb : ∀ j x, x ∈ u → (L.t j).symm (b j x) ∈ u)
    (hm : ∀ j x, x ∈ u → E.r x (b j x)) :
    ∃ a : H X, (∀ x, E.r x (a x)) ∧ (∀ x ∉ v, a x = x) ∧
      ∀ j x, x ∈ u → a (L.t j x) = b j x := by
  classical
  have h (x : X) : ∃ y, (x ∉ v → y = x) ∧
      ∀ j z, z ∈ u → L.t j z = x → y = b j z := by
    by_cases hx : x ∈ v
    · obtain ⟨j,z,hz,rfl⟩ := L.cover x hx
      refine ⟨b j z,fun hn => (hn hx).elim,?_⟩
      intro k w hw e
      have he := L.disj hw hz e
      subst k; rw [(L.t j).injective e]
    · exact ⟨x,fun _ => rfl,fun j z hz e => (hx (e ▸ L.into j z hz)).elim⟩
  choose f off act using h
  have on' (j x) (hx : x ∈ u) : f (L.t j x) = b j x := act _ _ _ hx rfl
  have moves (x) : E.r x (f x) := by
    by_cases hx : x ∈ v
    · obtain ⟨j,z,hz,rfl⟩ := L.cover x hx
      rw [on' _ _ hz]; exact E.eqv.trans (E.eqv.symm (L.move _ _)) (hm _ _ hz)
    · rw [off x hx]; exact E.eqv.refl _
  have inside (x) (hx : x ∈ v) : f x ∈ v := by
    obtain ⟨j,z,hz,rfl⟩ := L.cover x hx
    rw [on' _ _ hz]; exact L.at_level _ (hb _ _ hz)
  have inj : Function.Injective f := by
    intro x y e
    by_cases hx : x ∈ v
    · have hy : y ∈ v := by
        by_contra hn; apply hn; rw [← off y hn,← e]; exact inside x hx
      obtain ⟨j,z,hz,rfl⟩ := L.cover x hx
      obtain ⟨k,w,hw,rfl⟩ := L.cover y hy
      rw [on' _ _ hz,on' _ _ hw] at e
      have he := L.same (hb j _ hz) (show (L.t k).symm (b j z) ∈ u by rw [e]; exact hb _ _ hw)
      subst k; rw [(b j).injective e]
    · by_cases hy : y ∈ v
      · exact (hx (by rw [← off x hx,e]; exact inside y hy)).elim
      · rwa [off x hx,off y hy] at e
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ v
    · obtain ⟨j,z,hz,rfl⟩ := L.cover x hx
      apply ((b j).continuous.comp (L.t j).symm.continuous).continuousAt.congr_of_eventuallyEq
      filter_upwards [((L.t j).isOpenMap u L.base.2).mem_nhds (mem_image_of_mem _ hz)]
        with y hy
      obtain ⟨w,hw,rfl⟩ := hy
      simp only [Function.comp_apply,Homeomorph.symm_apply_apply,on' _ _ hw]
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [L.total.1.isOpen_compl.mem_nhds hx] with z hz using off z hz
  obtain ⟨a,ha⟩ := homeo_of_move cont inj moves
  exact ⟨a,fun x => by rw [ha]; exact moves x,fun x h => (ha _).trans (off x h),
    fun _ _ hx => (ha _).trans (on' _ _ hx)⟩

end Levels

structure Links (A : Atlas E s) (L : Levels E u v J) where
  r : J → J
  c : J → H X
  chart : ∀ j z, z ∈ u → A.has (c j) (L.t (r j) z)
  target : ∀ j z, z ∈ u → (L.t j).symm (c j (L.t (r j) z)) ∈ u
  agree : ∀ j k z w, z ∈ u → w ∈ u →
    A.rel (c j (L.t (r j) z)) (c k (L.t (r k) w)) → r j = r k

end Paper9.Germ
