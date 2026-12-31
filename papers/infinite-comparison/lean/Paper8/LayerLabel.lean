import Paper8.LayerSuccessor
import Paper8.GrowthOpen
import Paper8.Translates

/-! §6. Count actual destinations with their class modulo the finite-orbit
subgroup, retaining the distinct quotient labels in the greedy test. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G Q R X : Type} [Group G] [Group Q] [Group R] [MulAction G X]

lemma label_advantage (π : G →* Q) (ρ : G →* R) (D : Finset G) (U C : Set X) (x : X)
    (cnt : (readings ρ (kernelDiff π D) U x).card < (readings ρ D C x).card) :
    Greedy.Advantage (fun _ : Unit => D) (fun _ => π) (fun _ => U) (fun _ => C) () x := by
  let : MulAction G (R × X) :=
    { smul := fun g z => (ρ g * z.1, g • z.2)
      one_smul := fun z => Prod.ext (by change ρ 1 * z.1 = _; simp) (one_smul _ _)
      mul_smul := fun g h z => Prod.ext (by change ρ (g*h) * z.1 = ρ g * (ρ h * z.1); rw [map_mul,mul_assoc]) (mul_smul _ _ _) }
  refine ⟨R × X,inferInstance,Prod.snd,(1,x),fun _ _ => rfl,rfl,?_⟩
  have he (g : G) : g • ((1:R),x) = (ρ g,g • x) := Prod.ext (mul_one _) rfl
  let T := Greedy.targets (fun _ : Unit => D) (fun _ => π) Prod.snd ((1:R),x) (fun _ => C) ()
  have sub : readings ρ D C x ⊆ T.image Prod.snd := by
    intro z hz
    obtain ⟨⟨d,hd,rfl⟩,hy⟩ := mem_readings.mp hz
    simp only [T, Greedy.targets,mem_image,mem_filter,he]
    exact ⟨_,⟨⟨d,hd,rfl⟩,hy⟩,rfl⟩
  rw [Greedy.sources,card_sigma,Fintype.sum_unique]
  refine lt_of_eq_of_lt ?_ (cnt.trans_le ((card_le_card sub).trans card_image_le))
  congr 1
  ext z
  simp only [mem_filter,mem_image,he,mem_readings,kernelDiff]

theorem labeled_cover [MetricSpace X] [ContinuousConstSMul G X]
    (π : G →* Q) (ρ : G →* R) {E : Finset Q} {D : Finset G}
    {A U C O : Set X} (hA : IsCompact A) (hU : IsOpen U) (sub : A ⊆ U)
    (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    (labels : ∀ d ∈ D, π d ∈ E)
    (cnt : ∀ x ∈ A, (readings ρ (kernelDiff π D) U x).card < (readings ρ D C x).card) :
    HasLabeledCover π E A O := by
  have pieces : Greedy.Pieces (fun _ : Unit => D) (fun _ => π)
      (fun _ => A) (fun _ => U) O := by
    apply lemma1_general _ _ (fun _ => hA) (fun _ => hU) (fun _ => sub) hc ho hco
    rintro ⟨⟩ x hx
    exact label_advantage π ρ D U C x (cnt x hx)
  obtain ⟨W,hw,cover,sep⟩ := pieces
  refine ⟨⟨D,inferInstance,fun d => W () d.val,Subtype.val,
    fun d => (hw () d.val d.property).1,?_,
    fun d => (hw () d.val d.property).2.2,fun d => labels d.val d.property,?_⟩⟩
  · intro x hx
    obtain ⟨d,hd,he⟩ := cover () x hx
    exact ⟨⟨d,hd⟩,he⟩
  · intro a b x y hx hy hl he
    exact Subtype.ext (sep () _ a.property () _ b.property hl x hx y hy he).2

lemma labeled_cost (π : G →* Q) (ρ : G →* R) {F T : Finset G}
    (ht : ∀ t ∈ T, π t = 1) (U : Set X) (x : X) {l n : ℕ}
    (bound : ∀ s ∈ kernelDiff π F, l * (readings ρ (T⁻¹ * {s} * T) U x).card ≤ n) :
    l * (readings ρ (kernelDiff π (F*T)) U x).card ≤ (kernelDiff π F).card * n := by
  let B (s : G) := readings ρ (T⁻¹ * {s} * T) U x
  have sub : readings ρ (kernelDiff π (F*T)) U x ⊆ (kernelDiff π F).biUnion B := by
    intro z hz
    obtain ⟨⟨g,hg,rfl⟩,hy⟩ := mem_readings.mp hz
    obtain ⟨d,hd,e,he,hl,rfl⟩ := mem_kernelDiff.mp hg
    obtain ⟨f,hf,a,ha,rfl⟩ := mem_mul.mp hd
    obtain ⟨w,hw,b,hb,rfl⟩ := mem_mul.mp he
    simp only [map_mul,ht _ ha,ht _ hb,mul_one] at hl
    refine mem_biUnion.mpr ⟨_,mem_kernelDiff.mpr ⟨_,hf,_,hw,hl,rfl⟩,
      mem_readings.mpr ⟨⟨_,present.mpr ⟨_,ha,_,hb,?_⟩,rfl⟩,hy⟩⟩
    simp only [mul_inv_rev,mul_assoc]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  exact (sum_le_sum bound).trans_eq (by simp)
end Paper8.Layer
