import Paper9.PrintedRemarks
import Paper9.AFFlipStabilizers

/-! §1.3. Degenerate factors in G(b,c) and the example with
uncountably many stabilizers in both families. -/
open Set
namespace Paper9.Printed
open Embed
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A locally finite group is the product with a trivial first factor. -/
theorem Gb_finite_factor [Countable G] (lf : LocallyFiniteGroup G)
    (hm : MulAction.IsMinimal G X) : SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGb' ⊤ ((MulEquiv.uniqueProd : Unit × G ≃* G).trans Subgroup.topEquiv.symm)
    (virtually_of_polycyclic (.trivial _)) lf hm

/-- A virtually polycyclic group is the product with a trivial second factor. -/
theorem Gb_poly (p : VirtuallyPolycyclic G) (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGb' ⊤ ((MulEquiv.prodUnique : G × Unit ≃* G).trans Subgroup.topEquiv.symm) p
    (fun _ => Set.toFinite _) hm

/-- An abelian subgroup has trivial quotient by its center. -/
theorem Gc_abelian [Countable G] (W : Subgroup G) [W.FiniteIndex] [IsMulCommutative W]
    (hm : MulAction.IsMinimal G X) : SingleHomeomorphism (Orbit G (X := X)) := by
  apply theoremGc' W _ hm
  have : Finite (W ⧸ Subgroup.center W) := by
    rw [Subgroup.center_eq_top]
    infer_instance
  exact fun _ => Set.toFinite _

/-- The example after D is itself locally finite, so it lies in both
families. Both conclusions hold on the very space with the large fixed set. -/
theorem both_families :
    ∃ (L Y : Type) (_ : Group L) (_ : Countable L)
      (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : PerfectSpace Y)
      (_ : TotallyDisconnectedSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : MulAction L Y) (_ : ContinuousConstSMul L Y),
      LocallyFiniteGroup L ∧ LocallyFiniteGroup (L ⧸ Subgroup.center L) ∧
      MulAction.IsMinimal L Y ∧ ¬ Tower.Boundary L Y ∧
      ¬ (range (MulAction.stabilizer L (α := Y))).Countable ∧
      SingleHomeomorphism (Orbit L (X := Y)) := by
  obtain ⟨L,Y,g,c,m,k,n,p,t,s,b,a,d,lf,hm,h,f,_⟩ := AFFlip.example4_stabilizers
  refine ⟨L,Y,g,c,m,k,n,p,t,s,b,a,d,lf,?_,hm,h,f,Gb_finite_factor lf hm⟩
  let J : Subgroup L := ⊤
  apply (OrbitG.local_ker J J.subtype lf).quotient _ (QuotientGroup.mk'_surjective _)
  rintro _ ⟨u,hu,rfl⟩
  rw [show J.subtype u = 1 from hu]
  exact Subgroup.one_mem _

end Paper9.Printed
