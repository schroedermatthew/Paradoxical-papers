import Paper9.DimEndpoints
import Paper9.DimRise
import Paper9.DimBoxes
import Paper9.StabilizerGFinal

/-! §8.2, Theorem 22. Extend over each finitely generated abelian
layer and then the final finite quotient. -/

open TopologicalSpace
open scoped Classical Pointwise
namespace Paper9
open Dim Embed

theorem theorem22 : CJMST := by
  intro H _ p X _ _ _ _ _ _ free
  obtain ⟨M,n,fi,s⟩ := p.series
  have good : Good M X := by
    clear n fi
    induction s with
    | base => exact good_bot free
    | step _ le fg comm ih => exact rise le ih (boxes le fg comm)
  exact dimension (rise le_top good (finite_boxes M))


section
variable {G P A L X : Type} [Group G] [Group P] [CommGroup A] [Group L]
    [TopologicalSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X]

theorem theoremFa' [Countable G] (p : LocallyVirtuallyPolycyclic G)
    (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable) :
    EmbedsE0 (Orbit G (X := X)) :=
  theoremFa theorem22 p cs

theorem theoremFb' [Countable L] (H : Subgroup G) [H.FiniteIndex] (e : (P × L) ≃* H)
    (p : VirtuallyPolycyclic P) (lf : LocallyFiniteGroup L) :
    EmbedsE0 (Orbit G (X := X)) :=
  theoremFb theorem22 H e p lf

theorem theoremFc' [Countable L] [Countable A] (H : Subgroup G) [H.FiniteIndex]
    (e : (A × L) ≃* H) (lf : LocallyFiniteGroup L)
    (cs : (Set.range (fun x : X => (MulAction.stabilizer G x).comap
      ((H.subtype.comp e.toMonoidHom).comp (MonoidHom.inl A L)))).Countable) :
    EmbedsE0 (Orbit G (X := X)) :=
  theoremFc theorem22 H e lf cs

end

variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

theorem theoremGa' [Countable G] (p : LocallyVirtuallyPolycyclic G)
    (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable)
    (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  (theoremE' hm (lemma28 hm cs) p.amenable).mpr (theoremFa theorem22 p cs)

theorem theoremGa_poly' (p : VirtuallyPolycyclic G)
    (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  have := p.countable_group
  have := p.countable
  exact theoremGa theorem22 p.localize (Set.to_countable _) hm

theorem theoremGa_abelian' [Countable G]
    (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A]
    (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGa theorem22 (local_virtually_abelian A)
    (virtually_abelian_stabilizers hm A) hm

end Paper9
