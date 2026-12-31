import Paper5.GroveBalance

/-!
# Weighted transfer of the stopped vertex equations

Choose a finite set of possible neighbors, uniform over the layers
and closed under reversal of an edge followed by recentering. This
pairs each outgoing term with a translate of the incoming one.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
open Finset

def reverseArc (e : L × W) : L × W := (e.2.layer, ⟨e.2.pos⁻¹,e.1⟩)

theorem reverse_twice (e : L × W) : reverseArc (reverseArc e) = e := by
  simp [reverseArc]

variable (F : Family Γ X L) [Fintype L]

def offsets : Finset Γ := univ.biUnion fun l => (F.nbr ⟨1,l⟩).image V.pos

def sites : Finset W := ((F.offsets ∪ F.offsets.image Inv.inv) ×ˢ univ).image
  (fun p : Γ × L => V.mk p.1 p.2)

theorem mem_sites (v : W) : v ∈ F.sites ↔ v.pos ∈ F.offsets ∨ v.pos⁻¹ ∈ F.offsets := by
  constructor
  · intro h
    obtain ⟨⟨g,l⟩,hg,rfl⟩ := mem_image.mp h
    rcases mem_union.mp (mem_product.mp hg).1 with ha | ha
    · exact .inl ha
    obtain ⟨t,ht,eq⟩ := mem_image.mp ha
    change t⁻¹ = g at eq
    change g ∈ F.offsets ∨ g⁻¹ ∈ F.offsets
    exact .inr (by rwa [←eq,inv_inv])
  · intro h
    refine mem_image.mpr ⟨(v.pos,v.layer),mem_product.mpr ⟨mem_union.mpr ?_,mem_univ _⟩,rfl⟩
    exact h.imp_right fun hv => mem_image.mpr ⟨v.pos⁻¹,hv,inv_inv _⟩

theorem nbr_sites (l : L) : F.nbr ⟨1,l⟩ ⊆ F.sites :=
  fun v hv => (F.mem_sites v).mpr (.inl (mem_biUnion.mpr
    ⟨l,mem_univ _,mem_image.mpr ⟨v,hv,rfl⟩⟩))

theorem reverse_mem {e : L × W} (he : e ∈ (univ : Finset L) ×ˢ F.sites) : reverseArc e ∈ (univ : Finset L) ×ˢ F.sites := by
  have h := (F.mem_sites _).mp (mem_product.mp he).2
  refine mem_product.mpr ⟨mem_univ _,(F.mem_sites _).mpr ?_⟩
  simpa only [reverseArc,inv_inv] using h.symm

theorem reverse_set : ((univ : Finset L) ×ˢ F.sites).image reverseArc = (univ : Finset L) ×ˢ F.sites := by
  apply Finset.ext
  intro e
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact F.reverse_mem hv
  exact fun h => mem_image.mpr ⟨reverseArc e,F.reverse_mem h,reverse_twice _⟩

open Paper5.Fixed
namespace PathDefect
variable {F}
variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]
  {c : C(X,ℤ)} (B : F.PathDefect c)

def current (v w : W) := (B.weight v).comp F.stopProj * F.bit (v,w)

theorem current_shift (g : Γ) (v w : W) (z : F.Stopped) :
    B.current (g • v) (g • w) (g • z) = B.current v w z := by
  change B.weight (g • v) (g • z.val.1) * F.bit (g • v,g • w) (g • z) =
    B.weight v z.val.1 * F.bit (v,w) z
  rw [B.weight_shift,F.bit_apply,F.bit_apply]
  congr 1
  apply if_congr _ rfl rfl
  refine and_congr (F.eqv g _ _ _) (not_congr ?_)
  change (z.val.2 (g⁻¹ • g • v)).map (g • ·) = some (g • w) ↔ _
  rw [inv_smul_smul]
  cases z.val.2 v <;> simp [(MulAction.injective g).eq_iff]

theorem current_diff (v w : W) (z : F.Stopped) :
    B.current v w z - B.current w v z =
      B.weight v z.val.1 * (F.bit (v,w) z - F.bit (w,v) z) := by
  change B.weight v z.val.1 * F.bit (v,w) z - B.weight w z.val.1 * F.bit (w,v) z = _
  rw [mul_sub]
  by_cases h : F.edge z.val.1 w v
  · rw [B.weight_adj (show F.adj z.val.1 v w from .inr h)]
  simp [F.bit_apply,h]

theorem incoming (e : L × W) :
    B.current e.2 ⟨1,e.1⟩ =
      pull (reverseArc e).2.pos (B.current ⟨1,(reverseArc e).1⟩ (reverseArc e).2) := by
  ext z
  have h := B.current_shift e.2.pos⁻¹ e.2 ⟨1,e.1⟩ z
  change B.current ⟨e.2.pos⁻¹ * e.2.pos,e.2.layer⟩
    ⟨e.2.pos⁻¹ * 1,e.1⟩ (e.2.pos⁻¹ • z) = _ at h
  rw [inv_mul_cancel,mul_one] at h
  exact h.symm

theorem weighted :
    (∑ l : L, B.weight (V.mk 1 l) * F.rank (V.mk 1 l)).comp F.stopProj + B.pin ∈
      differences Γ F.Stopped := by
  let a : L × W → C(F.Stopped,ℤ) := fun e => B.current ⟨1,e.1⟩ e.2
  let b : L × W → C(F.Stopped,ℤ) := fun e => pull e.2.pos (a e)
  have h : (∑ l : L, B.weight (V.mk 1 l) * F.rank (V.mk 1 l)).comp F.stopProj + B.pin =
      ∑ e ∈ (univ : Finset L) ×ˢ F.sites, (a e - b (reverseArc e)) := by
    ext z
    rw [add_apply,ContinuousMap.comp_apply,B.pin_apply,sum_apply,←sum_add_distrib,sum_product,sum_apply]
    apply sum_congr rfl
    intro l _
    rw [mul_apply,sum_apply]
    have he (w : W) : (a (l,w) - b (reverseArc (l,w))) z =
        B.weight ⟨1,l⟩ z.val.1 * (F.bit (⟨1,l⟩,w) z - F.bit (w,⟨1,l⟩) z) := by
      have eq : b (reverseArc (l,w)) = B.current w ⟨1,l⟩ := (B.incoming (l,w)).symm
      rw [eq,sub_apply]
      exact B.current_diff _ _ _
    simp_rw [he,←mul_sum,F.balance z _ _ (F.nbr_sites l)]
    change B.weight ⟨1,l⟩ z.val.1 * F.r z.val.1 ⟨1,l⟩ + _ = _
    simp only [mul_add,mul_ite,mul_one,mul_zero]
  have hb : ∑ e ∈ (univ : Finset L) ×ˢ F.sites, b (reverseArc e) = ∑ e ∈ (univ : Finset L) ×ˢ F.sites, b e := by
    have hi : Function.Injective (reverseArc (Γ:=Γ) (L:=L)) :=
      (show Function.LeftInverse reverseArc reverseArc from reverse_twice).injective
    rw [←sum_image hi.injOn,F.reverse_set]
  rw [h,sum_sub_distrib,hb,←sum_sub_distrib]
  exact AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _

end PathDefect
end Paper5.Grove.Family
