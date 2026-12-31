import Paper5.GroveWeighted
import Paper5.GroveDetect

/-!
# Relations from invariant sets of layers (§5.2)

If no edge crosses the chosen set of layers, summing the vertex
equations over these layers yields a sum of differences. For constant
rank this is the multiple of the layer count appearing in (9).
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
open Finset
variable (F : Family Γ X L) [ContinuousConstSMul Γ X]

def layerCurrent (I : Finset L) (v w : W) : C(F.Whole,ℤ) :=
  if v.layer ∈ I then (F.bit (v,w)).comp F.includeWhole else 0

omit [ContinuousConstSMul Γ X] in
theorem layer_shift (I : Finset L) (g : Γ) (v w : W) (z : F.Whole) :
    F.layerCurrent I (g • v) (g • w) (g • z) = F.layerCurrent I v w z := by
  have h : (g • v).layer = v.layer := rfl
  unfold layerCurrent
  rw [h]
  split
  · exact F.bit_smul g z.val (v,w)
  rfl

theorem layer_incoming (I : Finset L) (e : L × W) :
    F.layerCurrent I e.2 ⟨1,e.1⟩ =
      pull (reverseArc e).2.pos (F.layerCurrent I ⟨1,(reverseArc e).1⟩ (reverseArc e).2) := by
  ext z
  have h := F.layer_shift I e.2.pos⁻¹ e.2 ⟨1,e.1⟩ z
  change F.layerCurrent I ⟨e.2.pos⁻¹ * e.2.pos,e.2.layer⟩
    ⟨e.2.pos⁻¹ * 1,e.1⟩ (e.2.pos⁻¹ • z) = _ at h
  rw [inv_mul_cancel,mul_one] at h
  exact h.symm

omit [ContinuousConstSMul Γ X] in
theorem layer_diff (I : Finset L)
    (hI : ∀ x v w, F.edge x v w → (v.layer ∈ I ↔ w.layer ∈ I)) (v w : W) (z : F.Whole) :
    F.layerCurrent I v w z - F.layerCurrent I w v z =
      if v.layer ∈ I then F.bit (v,w) z.val - F.bit (w,v) z.val else 0 := by
  have e : F.layerCurrent I w v z = if v.layer ∈ I then F.bit (w,v) z.val else 0 := by
    by_cases h : F.edge z.val.val.1 w v
    · unfold layerCurrent
      rw [if_congr (hI _ _ _ h) rfl rfl]
      split <;> rfl
    by_cases hw : w.layer ∈ I <;> simp [layerCurrent,hw,includeWhole,F.bit_apply,h]
  rw [e]
  by_cases hv : v.layer ∈ I
  · rw [ite_eq_left hv,ite_eq_left hv,layerCurrent,ite_eq_left hv];rfl
  rw [ite_eq_right hv,ite_eq_right hv,layerCurrent,ite_eq_right hv]
  exact sub_zero _

variable [Fintype L]

theorem layer_relation (I : Finset L)
    (hI : ∀ x v w, F.edge x v w → (v.layer ∈ I ↔ w.layer ∈ I)) :
    ((∑ l ∈ I, F.rank (V.mk 1 l)).comp F.stopProj).comp F.includeWhole ∈
      differences Γ F.Whole := by
  let a : L × W → C(F.Whole,ℤ) := fun e => F.layerCurrent I ⟨1,e.1⟩ e.2
  let b : L × W → C(F.Whole,ℤ) := fun e => pull e.2.pos (a e)
  have h : ((∑ l ∈ I, F.rank (V.mk 1 l)).comp F.stopProj).comp F.includeWhole =
      ∑ e ∈ (univ : Finset L) ×ˢ F.sites, (a e - b (reverseArc e)) := by
    ext z
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,sum_apply,sum_product,sum_apply]
    conv_lhs => rw [show I = univ.filter (· ∈ I) from by ext; simp,Finset.sum_filter]
    apply sum_congr rfl
    intro l _
    rw [sum_apply]
    have he (w : W) : (a (l,w) - b (reverseArc (l,w))) z =
        if l ∈ I then F.bit (⟨1,l⟩,w) z.val - F.bit (w,⟨1,l⟩) z.val else 0 := by
      have eq : b (reverseArc (l,w)) = F.layerCurrent I w ⟨1,l⟩ := (F.layer_incoming I (l,w)).symm
      rw [eq,sub_apply]
      exact F.layer_diff I hI _ _ _
    simp_rw [he]
    by_cases hl : l ∈ I
    · simp only [hl,↓reduceIte,F.balance z.val _ _ (F.nbr_sites l),
        z.property,add_zero]
      rfl
    simp [hl]
  have hb : ∑ e ∈ (univ : Finset L) ×ˢ F.sites, b (reverseArc e) =
      ∑ e ∈ (univ : Finset L) ×ˢ F.sites, b e := by
    have hi : Function.Injective (reverseArc (Γ:=Γ) (L:=L)) :=
      (show Function.LeftInverse reverseArc reverseArc from reverse_twice).injective
    rw [←sum_image hi.injOn,F.reverse_set]
  rw [h,sum_sub_distrib,hb,←sum_sub_distrib]
  exact AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _

/-- Equation (9) for any union of invariant layers. -/
theorem equation9 (k : ℤ) (hk : ∀ x v, F.r x v = k) (I : Finset L)
    (hI : ∀ x v w, F.edge x v w → (v.layer ∈ I ↔ w.layer ∈ I)) :
    (I.card * k) • (1 : C(F.Whole,ℤ)) ∈ differences Γ F.Whole := by
  have e : (I.card * k) • (1 : C(F.Whole,ℤ)) =
      ((∑ l ∈ I, F.rank (V.mk 1 l)).comp F.stopProj).comp F.includeWhole := by
    ext z
    simp [sum_apply,F.rank_apply,hk]
  rw [e]
  exact F.layer_relation I hI

end Paper5.Grove.Family
