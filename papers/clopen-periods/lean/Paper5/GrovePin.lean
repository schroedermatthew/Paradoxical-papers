import Paper5.GroveRegular

/-! # Counting every stop once in the pinned term -/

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

def term (l : L) : C(F.Stopped,ℤ) :=
  ⟨_,(F.stop_clopen ⟨1,l⟩).continuous_indicator
    ((B.weight ⟨1,l⟩).continuous.comp F.stopProj.continuous)⟩

def pin : C(F.Stopped,ℤ) := ∑ l, B.term l

theorem pin_apply (z : F.Stopped) :
    B.pin z = ∑ l : L, if V.mk 1 l ∈ F.stops z then
      B.weight (V.mk 1 l) z.val.1 else 0 := by
  rw [pin,sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : V.mk 1 l ∈ F.stops z
  · rw [ite_eq_left h]
    exact Set.indicator_of_mem (s := {z : F.Stopped | V.mk 1 l ∈ F.stops z}) h
      (fun z => B.weight (V.mk 1 l) z.val.1)
  · rw [ite_eq_right h]
    exact Set.indicator_of_notMem (s := {z : F.Stopped | V.mk 1 l ∈ F.stops z}) h
      (fun z => B.weight (V.mk 1 l) z.val.1)

theorem pin_smul (z : F.Stopped) (g : Γ) :
    B.pin (g • z) = ∑ l : L, if V.mk g⁻¹ l ∈ F.stops z then
      B.weight (V.mk g⁻¹ l) z.val.1 else 0 := by
  rw [pin_apply]
  apply Finset.sum_congr rfl
  intro l _
  have hv : g⁻¹ • V.mk 1 l = V.mk g⁻¹ l := by
    change V.mk (g⁻¹ * 1) l = _
    rw [mul_one]
  have he := B.weight_shift g z.val.1 (g⁻¹ • V.mk 1 l)
  rw [smul_inv_smul,hv] at he
  apply if_congr _ he rfl
  exact (F.stop_iff z g _).trans (by rw [hv])

theorem pin_on (z : F.Stopped) {T : Finset W} (ht : F.stops z = T) (g : Γ) :
    B.pin (g • z) = ∑ p ∈ T, if g = p.pos⁻¹ then B.weight p z.val.1 else 0 := by
  rw [pin_smul,ht]
  let f := fun p => B.weight p z.val.1
  have e (l : L) :
      (if V.mk g⁻¹ l ∈ (T : Set W) then f ⟨g⁻¹,l⟩ else 0) =
        ∑ p ∈ T, if p = V.mk g⁻¹ l then f p else 0 := by
    simp
  refine Eq.trans (b := ∑ l, ∑ p ∈ T, if p = V.mk g⁻¹ l then f p else 0) ?_ ?_
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [←e]
    by_cases hh : V.mk g⁻¹ l ∈ T <;> simp [hh,f]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨a,j⟩ _
  by_cases he : a = g⁻¹
  · subst a
    simp [f]
  have hn : g ≠ a⁻¹ := fun h => he (by rw [h,inv_inv])
  simp [he,hn]

theorem pin_total (z : F.Stopped) {T : Finset W} (ht : F.stops z = T) :
    Function.HasFiniteSupport (fun g : Γ => B.pin (g • z)) ∧
    total Γ (B.pin) z = ∑ p ∈ T, B.weight p z.val.1 := by
  let P := T.image (fun p => p.pos⁻¹)
  have hs : Function.support (fun g : Γ => B.pin (g • z)) ⊆ (P : Set Γ) := by
    intro g hg
    by_contra h
    apply hg
    change B.pin (g • z) = 0
    rw [B.pin_on z ht]
    exact Finset.sum_eq_zero fun p hp => ite_eq_right
      (fun e => h (Finset.mem_image.mpr ⟨p,hp,e.symm⟩))
  refine ⟨P.finite_toSet.subset hs,?_⟩
  rw [total,finsum_eq_sum_of_support_subset _ hs]
  simp_rw [B.pin_on z ht]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p hp => by
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_image.mpr ⟨p,hp,rfl⟩)]

theorem residual_total (z : F.Stopped) {T : Finset W} (ht : F.stops z = T) :
    total Γ (B.f - B.pin) z =
      total Γ B.f z - ∑ p ∈ T, B.weight p z.val.1 := by
  obtain ⟨hf,he⟩ := B.pin_total z ht
  rw [←he]
  exact finsum_sub_distrib (B.finite (by rw [ht];simp)) hf

theorem residual_one (z : F.Stopped) (p : W) (hz : F.stops z = {p}) :
    total Γ (B.f - B.pin) z = 0 := by
  rw [B.residual_total z (T := {p}) (by simpa using hz),Finset.sum_singleton,
    B.weight_eq hz, sub_self]

theorem residual_slide (hp : p ∈ F.stops z) (hz : (F.stops z).Finite)
    {i : W} (hi : F.adj z.val.1 p i) :
    total Γ (B.f - B.pin) z = total Γ (B.f - B.pin) (F.slide hp hi) := by
  let T := (hz.sdiff (t := {p})).toFinset
  have ht : (T : Set W) = F.stops z \ {p} := Set.Finite.coe_toFinset _
  have hv : F.stops z = ↑(insert p T) := by
    rw [Finset.coe_insert,ht]
    ext; simp; grind
  have hw : F.stops (F.slide hp hi) = ↑(insert (i) T) := by
    rw [Finset.coe_insert,ht,F.slide_stops]
  have hne : i ∉ T := by
    change i ∉ (T : Set W)
    rw [ht]
    intro h
    have hh := Step.head ⟨hi,by simp [hp.2]⟩ z.property
    have bad := h.1.2.symm.trans hh
    contradiction
  rw [B.residual_total _ hv,B.residual_total _ hw,B.slide_total hp hz hi,
    Finset.sum_insert (show p ∉ T by change p ∉ (T : Set W);rw [ht];simp),
    Finset.sum_insert hne]
  exact congrArg (fun a => total Γ B.f (F.slide hp hi) -
    (a + ∑ v ∈ T, B.weight v z.val.1)) (B.weight_adj hi).symm

theorem translate_stop (hp : p ∈ F.stops z) (hz : (F.stops z).Finite)
    (h : F.Linked z.val.1 p q) :
    ∃ w : F.Stopped, F.stops w = insert q (F.stops z \ {p}) ∧
      w.val.1 = z.val.1 ∧ total Γ (B.f - B.pin) z = total Γ (B.f - B.pin) w := by
  induction h with
  | self => exact ⟨z,by ext; simp; grind,rfl,rfl⟩
  | @edge v i h hi ih =>
    obtain ⟨w,hw,hx,he⟩ := ih
    have hv : v ∈ F.stops w := hw.symm ▸ Set.mem_insert _ _
    have hf : (F.stops w).Finite := by rw [hw]; exact hz.sdiff.insert _
    have hj : F.adj w.val.1 v i := by rw [hx]; exact hi
    refine ⟨F.slide hv hj,?_,hx,he.trans (B.residual_slide hv hf hj)⟩
    rw [F.slide_stops,hw]
    have hn : v ∉ F.stops z \ {p} := fun e => e.2 (h.unique hp e.1).symm
    ext; simp; grind



end PathDefect
end Paper5.Grove.Family
