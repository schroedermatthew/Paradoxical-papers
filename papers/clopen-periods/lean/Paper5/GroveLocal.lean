import Paper5.GrovePin

/-! # Local sums over finite sets of stops -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v p q i j : V Γ L} {z w : F.Stopped}
local notation "W" => V Γ L

open Paper5.Fixed
namespace PathDefect
variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]
  {c : C(X,ℤ)} (B : F.PathDefect c)
variable [Fintype L]

def residual := B.f - B.pin

def view := B.D.image V.pos ∪ ({1} : Finset Γ)

theorem witness (z : F.Stopped) (h : B.residual z ≠ 0) :
    ∃ v ∈ F.stops z, v.pos ∈ B.view := by
  by_cases he : B.f z = 0
  · have hn : B.pin z ≠ 0 := fun h' => h (sub_eq_zero.mpr (he.trans h'.symm))
    rw [pin_apply] at hn
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨⟨1,l⟩,by_contra fun e => hl (ite_eq_right e),Finset.mem_union_right _ (by simp)⟩
  obtain ⟨v,hv,he'⟩ := B.supp _ he
  exact ⟨v,he',Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩

theorem footprint_at (z : F.Stopped) (g : Γ) (h : B.residual (g • z) ≠ 0) :
    ∃ v ∈ F.stops z, g * v.pos ∈ B.view := by
  obtain ⟨w,hw,he⟩ := B.witness _ h
  refine ⟨g⁻¹ • w,(F.stop_iff _ g w).mp hw,?_⟩
  change g * (g⁻¹ * w.pos) ∈ _
  rwa [mul_inv_cancel_left]

def region (T : Finset W) := (B.view ×ˢ T).image fun t => t.1 * t.2.pos⁻¹

omit [CompactSpace X] [Fintype L] [TotallySeparatedSpace X] in
theorem region_mem {T : Finset W} {g : Γ} {v : W}
    (hv : v ∈ T) (he : g * v.pos ∈ B.view) : g ∈ B.region T :=
  Finset.mem_image.mpr ⟨(g * v.pos,v),Finset.mem_product.mpr ⟨he,hv⟩,mul_inv_cancel_right _ _⟩

theorem local_zero (T : Finset W) (h : ∀ z : F.Stopped,
    F.stops z ⊆ T → total Γ B.residual z = 0) :
    ∃ U : Finset W, ∀ z : F.Stopped, (∀ p ∈ U, p ∈ F.stops z → p ∈ T) →
      ∑ g ∈ B.region T, B.residual (g • z) = 0 := by
  let f := ∑ g ∈ B.region T, pull g B.residual
  have e (z : F.Stopped) : f z = ∑ g ∈ B.region T, B.residual (g • z) := by
    unfold f
    rw [sum_apply]
    rfl
  have hn : ∀ z : F.Stopped, F.stops z ⊆ T → f z = 0 := by
    intro z hz
    have hs : Function.support (fun g : Γ => B.residual (g • z)) ⊆ (B.region T : Set Γ) := by
      intro g hg
      obtain ⟨v,hv,he⟩ := B.footprint_at z g hg
      exact B.region_mem (hz hv) he
    rw [e,←finsum_eq_sum_of_support_subset _ hs]
    exact h _ hz
  have hc := ((isOpen_discrete ({0} : Set ℤ)).preimage f.continuous).isClosed_compl
  obtain ⟨U,hU⟩ := hc.isCompact.elim_finite_subcover
    (fun p : {v // v ∉ T} => {z : F.Stopped | p.val ∈ F.stops z})
    (fun p => (F.stop_clopen _).isOpen)
    (fun z hz => Set.mem_iUnion.mpr (by
      by_contra bad
      exact hz (hn _ (fun p hp => by_contra fun ha => bad ⟨⟨p,ha⟩,hp⟩))))
  refine ⟨U.image Subtype.val,fun z hz => (e z).symm.trans (by_contra fun hf => ?_)⟩
  obtain ⟨p,hp,he⟩ := Set.mem_iUnion₂.mp (hU hf)
  exact p.property (hz _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩) he)

theorem residual_empty {z : F.Stopped} (h : F.stops z ⊆ ∅) :
    total Γ B.residual z = 0 := by
  have he (g : Γ) : B.residual (g • z) = 0 := by
    by_contra e
    obtain ⟨v,hv,_⟩ := B.footprint_at _ g e
    exact h hv
  simp [total,he]

theorem singleton_total (p : W) (z : F.Stopped) (h : F.stops z ⊆ ({p} : Finset W)) :
    total Γ B.residual z = 0 := by
  by_cases hp : p ∈ F.stops z
  · exact B.residual_one z p (Set.Subset.antisymm (by simpa using h)
      (Set.singleton_subset_iff.mpr hp))
  exact B.residual_empty fun v hv => (hp ((Finset.mem_singleton.mp (h hv)) ▸ hv)).elim

end PathDefect
end Paper5.Grove.Family
