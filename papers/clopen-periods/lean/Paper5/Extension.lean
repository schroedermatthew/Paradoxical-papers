import Paper5.Recurrent
import Paper5.BoundaryPeriodOne

/-!
# A free minimal extension retaining the period (§10)

A clopen neighborhood gives a cylinder in the color product and one
open set downstairs. Minimality downstairs and the marker lemma
let us impose a return simultaneously on all orbits.
-/

namespace Paper5.Insert
open Set Topology TopologicalSpace
variable {Γ B Z : Type} [Group Γ] [Countable Γ]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
  [CompactSpace B] [MetrizableSpace B] [ZeroDimensionalSpace B] [MulAction.IsMinimal Γ B]

omit [TopologicalSpace B] [Countable Γ] [ContinuousConstSMul Γ B] [CompactSpace B] [MetrizableSpace B]
    [ZeroDimensionalSpace B] [MulAction.IsMinimal Γ B] in
theorem free (g : Γ) (x : B × ColorSpace Γ) (e : g • x = x) : g = 1 :=
  ColorSpace.free g x.2 (congrArg Prod.snd e)

/-- Extra separation can be required for simultaneous insertions in other layers. -/
theorem return_map {O : Set (B × ColorSpace Γ)} (ho : IsOpen O) (hne : O.Nonempty)
    {F : Set Γ} (hF : F.Finite) :
    ∃ (D : Set (B × ColorSpace Γ)), IsClopen D ∧ Separated D F ∧
      (∃ H : Finset Γ, ∀ x : B × ColorSpace Γ, ∃ g ∈ H, g⁻¹ • x ∈ D) ∧
      ∃ f : C(B × ColorSpace Γ, B × ColorSpace Γ),
        (∀ (g : Γ) x, f (g • x) = g • f x) ∧ MapsTo f D O := by
  obtain ⟨⟨b,c⟩,h⟩ := hne
  obtain ⟨V,hv,Q,hq,hsub⟩ := Filter.mem_prod_iff.mp
    (show O ∈ 𝓝 b ×ˢ 𝓝 c by rw [← nhds_prod_eq]; exact ho.mem_nhds h)
  obtain ⟨P,⟨hP,hb⟩,hPV⟩ := isTopologicalBasis_isClopen.nhds_hasBasis.mem_iff.mp hv
  obtain ⟨K,hK,install⟩ := install_colors (Prod.snd : B × ColorSpace Γ → _)
    continuous_snd (fun _ _ => rfl) hq
  have hit (x : B × ColorSpace Γ) : ∃ g : Γ, g • x ∈ Prod.fst ⁻¹' P := by
    obtain ⟨g,hg⟩ := IsOpen.exists_smul_mem Γ x.1 hP.isOpen ⟨b,hb⟩
    exact ⟨g,hg⟩
  obtain ⟨D,hD,hd,sep,hh⟩ := marker (free (B := B))
    (hP.preimage continuous_fst) hit (hK.union hF)
  obtain ⟨f,hf,he,hfD⟩ := install D hd (sep.mono subset_union_left)
  refine ⟨D,hd,sep.mono subset_union_right,hh,
    ⟨fun x => (x.1,f x),continuous_fst.prodMk hf⟩,fun g x => Prod.ext rfl (he g x),?_⟩
  intro x hx
  change (x.1,f x) ∈ O
  exact hsub ⟨hPV (@hD x hx), hfD x hx⟩

variable [Infinite Γ] [Nonempty B] [TopologicalSpace Z] [MulAction Γ Z]
  [ContinuousConstSMul Γ Z] [Nonempty Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]

/-- Proposition 13, without the optional amenability requirement.
One extension works simultaneously for every finite charge group. -/
theorem minimal_extension (hf : ∀ (g : Γ) (z : Z), g • z = z → g = 1)
    (hp : period Γ (B × Z) = period Γ B) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = period Γ B ∧ (∃ p : C(X,B), ∀ (g : Γ) x, p (g • x) = g • p x) ∧
      ∀ (R : Type) [AddCommGroup R] [One R] [Finite R],
        Charge Γ (B × Z) R → Nonempty (Charge Γ X R) := by
  obtain ⟨k,hk⟩ := ColorSpace.receives_free_action hf
  let W := B × ColorSpace Γ
  let seed : C(B × Z,W) :=
    ⟨fun x => (x.1,k x.2),continuous_fst.prodMk (k.continuous.comp continuous_snd)⟩
  have hseed (g : Γ) (x : B × Z) : seed (g • x) = g • seed x := Prod.ext rfl (hk g x.2)
  have push (r : ℝ) (_ : 0 < r) (_ : r ≤ 1) (O : Set W) (ho : IsOpen O) (hne : (O ∩ univ).Nonempty) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ T : C(W,W), (∀ (g : Γ) x, T (g • x) = g • T x) ∧
        MapsTo T univ univ ∧ ∃ H : Finset Γ, ∀ x ∈ (univ : Set W), ∃ g ∈ H, g⁻¹ • T x ∈ O := by
    obtain ⟨D,_,_,⟨H,hh⟩,f,he,hm⟩ := return_map ho (hne.mono inter_subset_left) finite_empty
    refine ⟨1,one_pos,le_rfl,f,he,fun _ _ => mem_univ _,H,fun x _ => ?_⟩
    obtain ⟨g,hg,h⟩ := hh x
    exact ⟨g,hg,by rw [← he]; exact hm h⟩
  obtain ⟨X,hc,hn,_,hm,hper,hq⟩ := realize (fun _ => univ) (fun _ _ _ _ => mem_univ _)
    seed hseed (fun _ _ _ => mem_univ _) (ContinuousMap.id W) (fun _ _ => rfl)
    push ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl) hp
  let _ : Nonempty X := hn.to_subtype
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hc.isCompact
  let _ : MetrizableSpace X := (Topology.IsEmbedding.subtypeVal (p := fun w => w ∈ X)).metrizableSpace
  have hfree : Paper1.IsFreeAction Γ X := fun g x e => free g x.val (congrArg Subtype.val e)
  have hcan := StageLimit.cantor_of_free_minimal (Γ := Γ) (W := X) hfree
  exact ⟨X,inferInstance,hcan,inferInstance,inferInstance,hfree,hm,hper,
    ⟨⟨fun x => x.val.1,continuous_fst.comp continuous_subtypeVal⟩,fun _ _ => rfl⟩,hq⟩

/-- Theorem D at infinite period. This works for every countably infinite group. -/
theorem theoremD_infinite (Γ : Type) [Group Γ] [Countable Γ] [Infinite Γ] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = 0 := by
  let _ : MulAction Γ Unit := { smul := fun _ x => x, one_smul := fun _ => rfl,
                                mul_smul := fun _ _ _ => rfl }
  let _ : ContinuousConstSMul Γ Unit := ⟨fun _ => continuous_id⟩
  let _ : MulAction.IsMinimal Γ Unit := ⟨fun x y => subset_closure ⟨1,Subsingleton.elim _ _⟩⟩
  obtain ⟨Z,t,hc,a,c,hf,⟨μ⟩⟩ := rational_free_charge Γ
  have h₀ : period Γ Unit = 0 :=
    (μ.push (Y := Unit) ⟨fun _ => (),continuous_const⟩ (fun _ _ => rfl)).infinite_period
  have h₁ : period Γ (Unit × Z) = 0 :=
    (μ.push ⟨fun z => ((),z), continuous_const.prodMk continuous_id⟩ (fun _ _ => rfl)).infinite_period
  obtain ⟨X,tX,hX,aX,cX,freeX,minX,hp,_,_⟩ := minimal_extension hf (h₁.trans h₀.symm)
  exact ⟨X,tX,hX,aX,cX,freeX,minX,hp.trans h₀⟩

end Paper5.Insert
