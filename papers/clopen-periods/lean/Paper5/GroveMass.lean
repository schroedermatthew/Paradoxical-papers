import Paper5.GroveLocal

/-! # The finite-stop orbit identity for locally finite families of forests

Induct on the finite set containing all stops. Move one stop away from
the rest. The resulting orbit sum splits into a sum attached to the old
window and a sum attached to the newly isolated stop.
-/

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

theorem separated (T : Finset W) (h : ∀ z : F.Stopped,
    F.stops z ⊆ T → total Γ B.residual z = 0) (x : X) (p : W) (hp : F.active x p) :
    ∃ q, F.Linked x p q ∧ ∀ z : F.Stopped, F.stops z ⊆ insert q (T : Set W) →
      total Γ B.residual z = 0 := by
  obtain ⟨U,hU⟩ := B.local_zero T h
  choose J hV using fun l => B.local_zero {V.mk 1 l} (B.singleton_total _)
  let K := Finset.univ.biUnion (fun l => insert (V.mk (1 : Γ) l) (J l))
  let P := B.region T
  let Z := ((P ×ˢ B.view) ×ˢ (Finset.univ : Finset L)).image
    (fun t => V.mk (t.1.1⁻¹ * t.1.2) t.2)
  obtain ⟨q,hq,hd⟩ := far_linked hp K (U ∪ T ∪ Z)
  have hh (v : W) (hv : v ∈ K) : q.pos • v ∉ U ∪ T ∪ Z :=
    fun e => Finset.disjoint_left.mp hd e (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  have hq' : q ∉ U ∪ T ∪ Z := by
    have h' := hh ⟨1,q.layer⟩ (Finset.mem_biUnion.mpr
      ⟨q.layer,Finset.mem_univ _,Finset.mem_insert_self _ _⟩)
    have e : q.pos • V.mk 1 q.layer = q := by
      change V.mk (q.pos * 1) q.layer = q
      rw [mul_one]
    rwa [e] at h'
  refine ⟨q,hq,fun z hz => ?_⟩
  have e₁ : ∑ g ∈ P, B.residual (g • z) = 0 :=
    hU z (fun v hv he => (hz he).resolve_left (by
      rintro rfl
      exact hq' (Finset.mem_union_left _ (Finset.mem_union_left _ hv))))
  have e₂ := hV q.layer (q.pos⁻¹ • z) (fun v hv e => by
    have he : q.pos • v ∈ F.stops z := by
      simpa only [smul_inv_smul] using (F.stop_smul q.pos (q.pos⁻¹ • z) v).mpr e
    have hne : q.pos • v ∉ U ∪ T ∪ Z := hh v (Finset.mem_biUnion.mpr
      ⟨q.layer,Finset.mem_univ _,Finset.mem_insert_of_mem hv⟩)
    have eq : q.pos • v = q := (hz he).resolve_right
      (fun e => hne (Finset.mem_union_left _ (Finset.mem_union_right _ e)))
    rw [Finset.mem_singleton]
    exact (inv_smul_smul q.pos v).symm.trans
      ((congrArg (q.pos⁻¹ • ·) eq).trans (by
        change V.mk (q.pos⁻¹ * q.pos) q.layer = _
        rw [inv_mul_cancel])))
  let Q := B.region {V.mk 1 q.layer}
  let R := Q.image (fun a => a * q.pos⁻¹)
  have hr : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro g hg hR
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨⟨b,v⟩,hb,e⟩ := Finset.mem_image.mp ha
    obtain ⟨hb,hv⟩ := Finset.mem_product.mp hb
    obtain rfl : v = V.mk 1 q.layer := Finset.mem_singleton.mp hv
    change b * (1 : Γ)⁻¹ = a at e
    rw [inv_one,mul_one] at e
    subst a
    apply hq'
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨((b * q.pos⁻¹,b),q.layer),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hg,hb⟩,Finset.mem_univ _⟩,by simp⟩
  have hs : Function.support (fun g : Γ => B.residual (g • z)) ⊆ (P ∪ R : Finset Γ) := by
    intro g hg
    obtain ⟨v,hv,he⟩ := B.footprint_at z g hg
    rcases hz hv with ev|h
    · subst v
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨g * q.pos,?_,mul_inv_cancel_right _ _⟩
      exact Finset.mem_image.mpr ⟨(g * q.pos,V.mk 1 q.layer),
        Finset.mem_product.mpr ⟨he,Finset.mem_singleton_self _⟩,by simp⟩
    · exact Finset.mem_union_left _ (B.region_mem h he)
  rw [total,finsum_eq_sum_of_support_subset _ hs,Finset.sum_union hr,e₁,zero_add]
  rw [Finset.sum_image (fun _ _ _ _ h => mul_right_cancel h)]
  simpa only [←mul_smul] using e₂

theorem zero_finite (z : F.Stopped) (hz : (F.stops z).Finite) :
    total Γ (B.f - B.pin) z = 0 := by
  suffices ∀ T : Finset W, ∀ z : F.Stopped, F.stops z ⊆ T →
      total Γ B.residual z = 0 from this hz.toFinset z (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w hw
    exact B.residual_empty (by simpa using hw)
  | @insert p T _ ih =>
    intro w hw
    by_cases hp : p ∈ F.stops w
    · obtain ⟨q,hq,he⟩ := B.separated T ih w.val.1 p hp.1
      obtain ⟨v,hv,_,e⟩ := B.translate_stop hp ((insert p T).finite_toSet.subset hw) hq
      refine e.trans (he v ?_)
      rw [hv]
      exact Set.insert_subset_insert fun _ ha =>
        (Finset.mem_insert.mp (hw ha.1)).resolve_left ha.2
    · exact ih w (fun v hv => (Finset.mem_insert.mp (hw hv)).resolve_left
        (by rintro rfl; exact hp hv))

end PathDefect
end Paper5.Grove.Family
