import Paper8.OrbitFiniteDefs
import Paper8.Effective

/-! Section 4.2, bounded kernel orbits. Apply the finite table argument
to a lift of any finite generating set in the effective kernel. -/

open Finset
open scoped Classical
namespace Paper8
namespace Effective

theorem local_of_bounded_orbits {G Q X : Type} [Group G] [Group Q] [MulAction G X]
    (π : G →* Q) (h : BoundedKernelOrbits π X) : LocalKernel (projection π X) := by
  intro S hs
  choose lift hl using onto π X
  let T := S.image lift
  have ht (t : G) (hm : t ∈ T) : π t = 1 := by
    obtain ⟨s,hmem,rfl⟩ := mem_image.mp hm
    rw [← commute (X := X) π,hl]
    exact hs s hmem
  let K := Subgroup.closure (T : Set G)
  let A := Subgroup.closure (S : Set (Image π X))
  have ker : K ≤ π.ker := (Subgroup.closure_le _).mpr fun g hg => ht g hg
  have sub : A ≤ K.map (push π X) := by
    apply (Subgroup.closure_le _).mpr
    exact fun s hm => ⟨lift s,Subgroup.subset_closure (mem_image_of_mem lift hm),hl s⟩
  obtain ⟨B,hB⟩ := h T ht
  choose F bound mem using hB
  obtain ⟨I,hi,code,faithful⟩ := OrbitFinite.word_codes T F bound mem
  choose w hw eq using fun a : A => Subgroup.mem_map.mp (sub a.property)
  suffices Finite A from Set.finite_coe_iff.mp this
  apply Finite.of_injective (fun a : A => code (w a))
  intro a b he
  apply Subtype.ext
  rw [← eq a,← eq b]
  apply Subtype.ext
  have act : ∀ x : X, w a • x = w b • x := faithful _ (hw a) _ (hw b) he
  have same : π (w a) = π (w b) :=
    (MonoidHom.mem_ker.mp (ker (hw a))).trans (MonoidHom.mem_ker.mp (ker (hw b))).symm
  exact Prod.ext same (Equiv.Perm.ext act)

end Effective
/-- The bounded-orbit alternative gives the desired cover for every
open target, using only the locally finite kernel comparison argument. -/
theorem bounded_orbits_cover {G Q X : Type} [Group G] [Group Q] [Infinite Q]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    (π : G →* Q) (hs : Function.Surjective π) (h : BoundedKernelOrbits π X)
    {O : Set X} (_ho : IsOpen O) (_hne : O.Nonempty) (hm : MulAction.IsMinimal G X)
    (local_cover : ∀ {H : Type} [Group H] [MulAction H X] [ContinuousConstSMul H X]
      (ρ : H →* Q), Function.Surjective ρ → LocalKernel ρ → MulAction.IsMinimal H X →
      ∃ E : Finset Q, HasLabeledCover ρ E Set.univ O) :
    ∃ E : Finset Q, HasLabeledCover π E Set.univ O :=
  effective_cover π hs (Effective.local_of_bounded_orbits π h) hm local_cover

end Paper8
