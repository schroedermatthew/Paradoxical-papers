import Paper8.ExampleFree
import Paper8.ExampleEndpoints
import Paper8.AllOrbits

/-! §§10.1, 10.3 and 11. Transport the two free-group towers to the
matrix presentation, and apply Theorem A(c) to both lamp groups. -/

namespace Paper8

theorem Towers.of_mulEquiv {G R : Type} [Group G] [Group R] {p : ℕ}
    (ht : Towers G p) (f : G ≃* R) : Towers R p := by
  classical
  intro E
  obtain ⟨B,q,sep,cover⟩ := ht (E.image f.symm)
  refine ⟨fun i => f '' B i,fun i => f (q i),?_,?_⟩
  · rintro e he d hd i j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    have eq := congrArg f.symm h
    simp only [map_mul,MulEquiv.symm_apply_apply] at eq
    obtain ⟨h₁,h₂⟩ := sep _ (Finset.mem_image_of_mem _ he) _
      (Finset.mem_image_of_mem _ hd) _ _ _ hx _ hy eq
    exact ⟨f.symm.injective h₁,h₂⟩
  · intro z
    obtain ⟨i,x,hx,eq⟩ := cover (f.symm z)
    exact ⟨i,f x,⟨x,hx,rfl⟩,by rw [← map_mul,eq,MulEquiv.apply_symm_apply]⟩

namespace Plane

theorem matrix_towers : Towers Q 2 := free_towers.of_mulEquiv freeEquiv

theorem comparison_H : ComparisonProperty H := by
  let : Infinite Q := Infinite.of_injective _ shear_injective
  let : Countable Q := distinct.countable
  let : Countable Rotate.Z := inferInstanceAs (Countable ℤ)
  exact theoremA_c_all_orbits Rotate.Z V ⟨2,by decide,matrix_towers⟩

end Plane

theorem comparison_regular_lamps (G : Type) [Group G] [Countable G] :
    ComparisonProperty (Wreath G (FreeGroup (Fin 2)) (FreeGroup (Fin 2))) := by
  let : Infinite Plane.Q := Infinite.of_injective _ Plane.shear_injective
  let : Infinite (FreeGroup (Fin 2)) := Infinite.of_injective _ Plane.freeEquiv.symm.injective
  let : Countable Plane.Q := Plane.distinct.countable
  let : Countable (FreeGroup (Fin 2)) := Plane.faithful.countable
  exact theoremA_c_regular G ⟨2,by decide,free_towers⟩

end Paper8
