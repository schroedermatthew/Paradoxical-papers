import Paper5.GroveProjection
import Paper5.GroveMass
import Paper5.GroveWeighted
import Paper5.GroveEliminate
import Paper5.GroveFamily
import Paper5.GroveDescends
import Paper5.GroveChoiceLayers

/-!
# Lemma 7 and Proposition 8, in the generality of §5

The base function may be nonconstant and active sets may vary.
The torsion condition is used in choosing a representative of
a finite marked tuple. It is unnecessary for reflection from
the stopped space.
-/
namespace Paper5
open Grove

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [Fintype L] (F : Family Γ X L)

/-- All relations on the base are weighted sums of vertex relations.
The coefficient is continuous, equivariant, constant on components
and zero at inactive vertices. -/
theorem lemma7 (hf : ∀ (g : Γ) (x : X), IsOfFinOrder g → g • x = x → g = 1) :
    F.Descends := by
  intro c hc
  obtain ⟨B⟩ := F.defect_of_boundary hc
  have he : B.f - B.pin ∈ differences Γ F.Stopped := by
    apply Family.Window.from_zero_totals hf _ _ B.zero_finite
    intro z hz
    by_contra bad
    obtain ⟨v,hv,_⟩ := B.witness z bad
    exact hz _ hv
  have h := (differences Γ F.Stopped).sub_mem he B.eqn
  rw [sub_sub_sub_cancel_left] at h
  refine ⟨fun v => -B.weight v,fun g x v => congrArg Neg.neg (B.weight_shift g x v),
    fun x v hv => ?_,fun x v w ht => congrArg Neg.neg (B.weight_linked ht),?_⟩
  · rw [neg_apply,B.weight_inactive hv,neg_zero]
  apply F.reflect
  have hw := (differences Γ F.Stopped).add_mem h B.weighted
  rw [←add_assoc,sub_add_eq_add_sub,sub_add_cancel] at hw
  simp only [neg_mul,Finset.sum_neg_distrib,sub_neg_eq_add]
  exact hw

variable {Y : Type} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [Nonempty Y]

/-- Proposition 8 for any mixing torsion factor of infinite period,
in particular the one constructed in (10). -/
theorem proposition8 {k m : ℤ} (ht : F.TypeK k) (μ : Charge Γ X ℤ) (mix : Mixing Γ Y)
    (hy : period Γ Y = 0) (free : ∀ g : Γ, IsOfFinOrder g → ∀ y : Y, g • y = y → g = 1)
    (hm : m • (1 : C(F.Whole × Y,ℤ)) ∈ differences Γ _) : k ∣ m :=
  Family.choice_of_descent ht μ mix hy
    (lemma7 (F.lift Y) (fun g z hg he => free g hg z.2 (congrArg Prod.snd he))) hm

namespace Printed

/-- Lemma 7 under the hypotheses on groups, bases, layers and edge orbits
of §5.1. The two conditions on the active set also follow from incidence. -/
theorem lemma7 {G S T : Type} [Group G] [Countable G] [Infinite G]
    [TopologicalSpace S] [Nonempty S] [CompactSpace S] [TopologicalSpace.MetrizableSpace S]
    [ZeroDimensionalSpace S] [MulAction G S] [ContinuousConstSMul G S]
    [Fintype T] [Nonempty T] (H : Hypotheses G S T)
    (_cl : ∀ v, IsClopen {x | H.active x v})
    (_eqv : ∀ (g : G) x v, H.active (g • x) (g • v) ↔ H.active x v)
    (hf : ∀ (g : G) (x : S), IsOfFinOrder g → g • x = x → g = 1)
    (f : C(S,ℤ)) (h : (f.comp H.family.stopProj).comp H.family.includeWhole ∈ differences G _) :
    ∃ a : V G T → C(S,ℤ), (∀ g : G, ∀ x v, a (g • v) (g • x) = a v x) ∧
      (∀ x v, ¬ H.active x v → a v x = 0) ∧
      (∀ x v w, H.family.Linked x v w → a w x = a v x) ∧
      f - ∑ t, a (V.mk 1 t) * H.family.rank (V.mk 1 t) ∈ differences G _ := by
  obtain ⟨a,he,hz,hl,hr⟩ := Paper5.lemma7 H.family hf f h
  exact ⟨a,he,fun x v ha => hz x v (mt (H.active_iff x v).mp ha),hl,hr⟩

/-- Proposition 8 for the specific product Y in (10), without any
additional assumptions on the product or on its action. -/
theorem proposition8 {G S T : Type} [Group G] [Countable G] [Infinite G]
    [TopologicalSpace S] [Nonempty S] [CompactSpace S] [TopologicalSpace.MetrizableSpace S]
    [ZeroDimensionalSpace S] [MulAction G S] [ContinuousConstSMul G S]
    [Fintype T] [Nonempty T] (H : Hypotheses G S T)
    (_cl : ∀ v, IsClopen {x | H.active x v})
    (_eqv : ∀ (g : G) x v, H.active (g • x) (g • v) ↔ H.active x v)
    {k m : ℤ} (ht : ∀ x v, H.active x v ∧ H.family.rank v x = k) (μ : Charge G S ℤ)
    (hm : m • (1 : C(H.family.Whole × TorsionFactor G,ℤ)) ∈ differences G _) : k ∣ m :=
  Paper5.proposition8 H.family
    (fun x v => ⟨(H.active_iff x v).mpr (ht x v).1, (ht x v).2⟩)
    μ (TorsionFactor.mixing G) (TorsionFactor.charge G).infinite_period
    (TorsionFactor.free G) hm

end Printed

end Paper5
