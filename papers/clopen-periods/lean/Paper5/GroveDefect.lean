import Paper5.GroveSlide

/-! # Lifting a base relation to the stopped compactification -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
open Filter Paper5.Fixed

theorem slide_near (F : Family Γ X L) [CompactSpace X] [TotallySeparatedSpace X]
    {z : F.Stopped} (hv : v ∈ F.stops z) (hi : F.adj z.val.1 v i) :
    Near Γ z (F.slide hv hi) := by
  intro f
  obtain ⟨U,hU⟩ := F.controls f
  suffices ∀ᶠ g : Γ in cofinite, ∀ w ∈ U, g⁻¹ • w ≠ v ∧ g⁻¹ • w ≠ i by
    filter_upwards [this] with g hg
    refine hU _ _ rfl fun w hw => ?_
    change (z.val.2 (g⁻¹ • w)).map (g • ·) = (flipped z.val.2 v i (g⁻¹ • w)).map (g • ·)
    rw [flipped,ite_eq_right (hg w hw).1,ite_eq_right (hg w hw).2]
  apply (eventually_all_finset U).mpr
  intro w _
  have h : Function.Injective (fun g : Γ => g⁻¹ • w) :=
    fun _ _ e => inv_injective (mul_right_cancel (congrArg V.pos e))
  apply mem_cofinite.mpr
  apply (((Set.finite_singleton i).insert v).preimage h.injOn).subset
  intro g hg
  exact or_iff_not_imp_left.mpr fun hn => by_contra fun he => hg ⟨hn,he⟩

variable [ContinuousConstSMul Γ X]

structure PathDefect (F : Family Γ X L) (c : C(X,ℤ)) where
  f : C(F.Stopped,ℤ)
  eqn : f - c.comp F.stopProj ∈ differences Γ _
  D : Finset (V Γ L)
  supp : ∀ z, f z ≠ 0 → ∃ v ∈ D, v ∈ F.stops z

theorem defect_of_boundary (F : Family Γ X L)
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] {c : C(X,ℤ)}
    (h : (c.comp F.stopProj).comp F.includeWhole ∈ differences Γ _) :
    Nonempty (F.PathDefect c) := by
  obtain ⟨a,ha,he⟩ := extend_difference F.includeWhole Subtype.val_injective (fun _ _ => rfl) h
  let f := c.comp F.stopProj - a
  have hs (z : F.Stopped) (hz : ∀ v, v ∉ F.stops z) : f z = 0 :=
    sub_eq_zero.mpr (congrArg (fun u : C(F.Whole,ℤ) => u ⟨z,hz⟩) he.symm)
  have hc := ((isOpen_discrete ({0} : Set ℤ)).preimage f.continuous).isClosed_compl
  obtain ⟨D,hD⟩ := hc.isCompact.elim_finite_subcover
    (fun v => {z : F.Stopped | v ∈ F.stops z})
    (fun v => (F.stop_clopen v).isOpen)
    (fun z hz => Set.mem_iUnion.mpr (by
      by_contra! no
      exact hz (hs z no)))
  refine ⟨⟨f,?_,D,fun z hz => ?_⟩⟩
  · rw [show f - c.comp F.stopProj = -a by unfold f; abel]
    exact (differences Γ _).neg_mem ha
  obtain ⟨v,hv,e⟩ := Set.mem_iUnion₂.mp (hD hz)
  exact ⟨v,hv,e⟩

namespace PathDefect
variable {c : C(X,ℤ)} (B : F.PathDefect c)

theorem finite {z : F.Stopped} (hz : (F.stops z).Finite) :
    Function.HasFiniteSupport (fun g : Γ => B.f (g • z)) := by
  apply ((B.D.finite_toSet.prod hz).image (fun p => p.1.pos * p.2.pos⁻¹)).subset
  intro g hg
  obtain ⟨v,hv,e⟩ := B.supp _ hg
  exact ⟨(v,g⁻¹ • v),⟨hv,(F.stop_iff _ _ _).mp e⟩,by
    change v.pos * (g⁻¹ * v.pos)⁻¹ = g
    simp⟩

def reads (p : W) : Finset Γ := B.D.image (fun v => v.pos * p.pos⁻¹)
def coef (p : W) : C(F.Stopped,ℤ) := ∑ g ∈ B.reads p, pull g B.f

theorem coef_eq {z : F.Stopped} {p : W} (h : F.stops z ⊆ {p}) : B.coef p z = total Γ B.f z := by
  have hs : Function.support (fun g : Γ => B.f (g • z)) ⊆ (B.reads p : Set Γ) := by
    intro g hg
    obtain ⟨v,hv,e⟩ := B.supp _ hg
    have he : g⁻¹ • v = p := h ((F.stop_iff _ _ _).mp e)
    refine Finset.mem_image.mpr ⟨v,hv,?_⟩
    rw [←he]
    change v.pos * (g⁻¹ * v.pos)⁻¹ = g
    simp
  rw [coef,sum_apply,total,finsum_eq_sum_of_support_subset _ hs]
  rfl

theorem slide_total [CompactSpace X] [TotallySeparatedSpace X] {z : F.Stopped}
    (hv : v ∈ F.stops z) (hz : (F.stops z).Finite) (hi : F.adj z.val.1 v i) :
    total Γ B.f z = total Γ B.f (F.slide hv hi) := by
  have e := (F.slide_near hv hi).zero B.eqn
  have hs (g : Γ) : (c.comp F.stopProj) (g • z) = (c.comp F.stopProj) (g • F.slide hv hi) := rfl
  simp only [sub_apply,hs,sub_sub_sub_cancel_right] at e
  have hm : (F.stops (F.slide hv hi)).Finite := by rw [F.slide_stops]; exact hz.sdiff.insert _
  rw [finsum_sub_distrib (B.finite hz) (B.finite hm)] at e
  exact sub_eq_zero.mp e

end PathDefect
end Paper5.Grove.Family
