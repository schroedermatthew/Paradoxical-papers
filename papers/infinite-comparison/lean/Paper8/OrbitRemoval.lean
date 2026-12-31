import Paper8.OrbitAmenable
import Paper8.OrbitLiftMeasure
import Paper8.OrbitLift
import Paper8.OrbitSpace
import Paper8.IndexTransfer

/-! §7.2. The actual orbit space of the kernel, with the induced
quotient action. This provides the finite-cover argument independently
of the direct counting proof of Theorem 7. -/

namespace Paper8.Orbit
variable {G Q X : Type} [Group G] [Group Q] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (π : G →* Q) {b : ℕ}

theorem covering (hb : Layer.OrbitSize π.ker X b) :
    CompactSpace (Space π X) ∧ T2Space (Space π X) ∧
      SecondCountableTopology (Space π X) ∧ TopologicalSpace.MetrizableSpace (Space π X) ∧
        IsCoveringMap (proj π : X → Space π X) := by
  obtain ⟨F,mem,card⟩ := fibers π hb
  have h := open_proj (X := X) π
  exact orbit_charts h.continuous h.isOpenMap h.surjective F mem card

theorem removal [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (hs : Function.Surjective π) (hb : Layer.OrbitSize π.ker X b)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (hn : NoInvariantProbability G X) (hy : ComparisonProperty Q)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨compact,_,_,metr,_⟩ := covering π hb
  obtain ⟨F,mem,card⟩ := fibers π hb
  obtain ⟨act,ct,he⟩ := action π hs X
  have h := open_proj (X := X) π
  let : MetricSpace (Space π X) := TopologicalSpace.metrizableSpaceMetric _
  let : MeasurableSpace (Space π X) := borel _
  let : BorelSpace (Space π X) := ⟨rfl⟩
  let : Nonempty (Space π X) := ⟨proj π (Classical.arbitrary X)⟩
  have hm' := factor_minimal π hm h.continuous h.surjective he
  have ha' := amenable π hs h.surjective he F mem card
    (fun u hu => continuous_fiber_sum h.continuous h.isOpenMap h.surjective F mem card ⟨u,hu⟩) ha
  have hn' := noInvariant_finite_factor π h.continuous h.isOpenMap h.surjective he F mem card hn
  let : Infinite (Space π X) := hn'.infinite
  refine lift_comparison_finite π hs hm h.continuous h.surjective he ?_ (hy _ hm' ha' hn') hv hne
  intro y
  exact (F y).finite_toSet.subset fun x hx => (mem y x).mpr hx

end Paper8.Orbit
