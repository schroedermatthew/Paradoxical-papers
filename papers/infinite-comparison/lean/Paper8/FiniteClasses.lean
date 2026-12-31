import Paper8.FiniteConjugation
import Mathlib.Data.Set.Finite.Lattice

/-! §5.1. Kernel conjugacy classes give a single finite set of possible
values, so no right correction of the lifts is needed. -/

namespace Paper8
variable {G Q : Type} [Group G] [Group Q]

/-- The example preceding Lemma 3. Only the conjugacy classes of
elements of A under the kernel are assumed finite. -/
theorem FiniteConjugation.of_finite_classes (π : G →* Q) (A : Subgroup G) [hA : A.Normal]
    (fc : ∀ t ∈ A, (Set.range fun n : π.ker => n.val * t * n.val⁻¹).Finite) :
    FiniteConjugation π A := by
  classical
  intro S T hs ht
  let C (t : G) := Set.range fun n : π.ker => n.val * t * n.val⁻¹
  have hZ : (⋃ t ∈ (↑T : Set G), C t).Finite :=
    T.finite_toSet.biUnion fun t he => fc t (ht _ he)
  refine ⟨hZ.toFinset,?_,fun _ h => ⟨1,h,fun i => ⟨(mul_one _).symm,?_⟩⟩⟩
  · intro z hz
    obtain ⟨t,he,n,rfl⟩ := Set.mem_iUnion₂.mp (hZ.mem_toFinset.mp hz)
    exact hA.conj_mem _ (ht t he) _
  · intro s he t he'
    have hn : (h i)⁻¹ * s * h i ∈ π.ker := by
      rw [MonoidHom.mem_ker]
      simp [hs s he]
    exact hZ.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨t,he',⟨_,hn⟩,rfl⟩)

end Paper8
