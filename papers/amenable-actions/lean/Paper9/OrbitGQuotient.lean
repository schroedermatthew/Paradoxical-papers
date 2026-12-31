import Paper9.OrbitGLiftMeasure
import Paper9.OrbitGAmenable

/-! Condition (N) implies the approximations of Proposition 31.
We put the orbit quotient on the compact space of section values. -/

open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal Classical
noncomputable section
namespace Paper9.OrbitG

variable {G Q X : Type} [Group G] [Group Q] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

def NullOrbit (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X]
    [MulAction G X] (K : Subgroup G) :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    ∀ g : G, g ∉ K → μ {x : X | Orb K x (g • x)} = 0

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction Q Y] [ContinuousConstSMul Q Y]

theorem quotient_free {ρ : G →* Q} [Finite ρ.ker] (sur : Function.Surjective ρ)
    (P : Embed.Projection G Q X Y ρ)
    (fiber : ∀ x y, P.π x = P.π y ↔ Orb ρ.ker x y)
    (action : ∀ g x, P.π (g • x) = ρ g • P.π x)
    (null : NullOrbit G X ρ.ker) : FreeAE Q Y := by
  intro ν hn hi q ne
  obtain ⟨g,rfl⟩ := sur q
  obtain ⟨μ,hμ,inv,pull⟩ := lift_measure P fiber action ν
  rw [← pull {x : Y | ρ g • x = x} (isClosed_eq (continuous_const_smul (ρ g)) continuous_id).measurableSet]
  apply measure_mono_null _ (null μ hμ inv g ne)
  intro x hx
  apply (fiber _ _).mp
  rw [action]
  exact Eq.symm hx

variable [CompactSpace X] [TotallyDisconnectedSpace X] [Nonempty X] [Countable Q]

theorem approx_image (D : Subgroup G) (ρ : D →* Q) [Finite ρ.ker]
    (sur : Function.Surjective ρ) (a : Amenable Q) (null : NullOrbit D X ρ.ker) :
    Approx X D (ρ.ker.map D.subtype) := by
  have : ContinuousConstSMul D X := ⟨fun d => continuous_const_smul d.val⟩
  obtain ⟨V,P,fiber⟩ := Embed.finite_projection (Embed.digits X) ρ sur
  let := P.action
  have : ContinuousConstSMul Q V := P.continuous
  have : Nonempty V := Nonempty.map P.π inferInstance
  have : CompactSpace V := ⟨by rw [← P.right.surjective.range_eq]; exact isCompact_range P.cont⟩
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  let q (g : G) := if h : g ∈ D then ρ ⟨g,h⟩ else 1
  have sq (g : D) : q g = ρ g := by simp [q,g.property]
  let F : Projection D (ρ.ker.map D.subtype) X Q V := {
    π := P.π
    cont := P.cont
    fiber := by
      intro x y
      rw [fiber]
      constructor
      · rintro ⟨g,hg,e⟩
        exact ⟨g,⟨g,hg,rfl⟩,e⟩
      rintro ⟨_,⟨g,hg,rfl⟩,e⟩
      exact ⟨g,hg,e⟩
    q := q
    onto := by
      intro u
      obtain ⟨g,rfl⟩ := sur u
      exact ⟨g,g.property,sq g⟩
    action := by
      intro g hg x
      rw [show q g = ρ ⟨g,hg⟩ from sq ⟨g,hg⟩]
      exact (P.op_proj ⟨g,hg⟩ x).symm }
  have free : FreeAE Q V :=
    quotient_free sur P fiber (fun g x => (P.op_proj g x).symm) null
  exact F.approx ((Set.toFinite (ρ.ker : Set D)).image D.subtype)
    (by rintro _ ⟨g,hg,rfl⟩; exact g.property) (uniform_amenable a free)

theorem approx_kernel [Countable G] (D : Subgroup G) (K : Subgroup D) [K.Normal] [Finite K]
    (a : Amenable (D ⧸ K)) (null : NullOrbit D X K) :
    Approx X D (K.map D.subtype) := by
  have : Finite (QuotientGroup.mk' K).ker := by rw [QuotientGroup.ker_mk']; infer_instance
  have h := approx_image (X := X) D (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) a
  rw [QuotientGroup.ker_mk'] at h
  exact h null

end Paper9.OrbitG
