import Paper9.TowerExceptional
import Paper9.EmbedMarkers

/-! §7.3. Theorem E with the two remaining tower estimates
as explicit inputs. The forward implication
requires only minimality. -/

open Set MeasureTheory
namespace Paper9
open Absorb Embed Tower
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MulAction G X]

/-- Theorem E, forward implication. -/
theorem theoremE_forward (hm : MulAction.IsMinimal G X)
    (h : SingleHomeomorphism (Orbit G (X := X))) : EmbedsE0 (Orbit G (X := X)) :=
  homeomorphism_embeds h hm.dense_orbit

variable [Countable G] [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

/-- Theorem E. The exceptional set can be empty. Only the
restriction of the given embedding to that set is used. -/
theorem theoremE (hm : MulAction.IsMinimal G X) (b : Boundary G X)
    (cap : Capture G X) (sm : Smoothing G X) :
    SingleHomeomorphism (Orbit G (X := X)) ↔ EmbedsE0 (Orbit G (X := X)) := by
  refine ⟨theoremE_forward hm,?_⟩
  rintro ⟨f,cf,fi,red⟩
  obtain ⟨R,hr,sub,_,C,c,t,s⟩ := proposition20 hm b cap sm
  apply proposition14 hr (orbit_eqv G) (fun _ _ => sub _ _) c t s
  exact ⟨fun z : C => f z,cf.comp continuous_subtypeVal,fi.comp Subtype.val_injective,
    fun _ _ => red _ _⟩

end Paper9
