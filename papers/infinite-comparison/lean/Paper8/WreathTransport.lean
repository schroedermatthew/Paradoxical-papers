import Paper8.FiniteConjugation
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Finset.Image

/-! §5.2 and the finite-index clause of Theorem A(c). Pull a quotient
and its conjugation condition back through a group isomorphism. -/

namespace Paper8
variable {H G Q : Type} [Group H] [Group G] [Group Q] {π : G →* Q}

theorem surjective_transport (hs : Function.Surjective π) (e : H ≃* G) :
    Function.Surjective (π.comp e.toMonoidHom) :=
  hs.comp e.surjective

/-- The witness set is pulled back before the lift list is given. The
same right multiplier then works in either presentation of the group. -/
theorem FiniteConjugation.transport (hc : FiniteConjugation π π.ker) (e : H ≃* G) :
    FiniteConjugation (π.comp e.toMonoidHom) (π.comp e.toMonoidHom).ker := by
  classical
  intro S T hs ht
  have hs' : ∀ s ∈ S.image e, π s = 1 := by
    intro s h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact hs a ha
  have ht' : ∀ t ∈ T.image e, t ∈ π.ker := by
    intro t h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact ht a ha
  obtain ⟨Z, hz, lift⟩ := hc _ _ hs' ht'
  refine ⟨Z.image e.symm, ?_, ?_⟩
  · intro z h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    change π (e (e.symm b)) = 1
    rw [e.apply_symm_apply]
    exact hz b hb
  intro p h
  obtain ⟨r, u, hu⟩ := lift p (fun i => e (h i))
  refine ⟨r, fun i => e.symm (u i), fun i => ⟨?_, ?_⟩⟩
  · change π (e (e.symm (u i))) = π (e (h i)) * r
    rw [e.apply_symm_apply]
    exact (hu i).1
  intro s hs₁ t ht₁
  have hst := (hu i).2 (e s) (Finset.mem_image_of_mem _ hs₁)
    (e t) (Finset.mem_image_of_mem _ ht₁)
  exact Finset.mem_image.mpr ⟨_, hst, by simp only [map_mul, map_inv, e.symm_apply_apply]⟩

end Paper8
