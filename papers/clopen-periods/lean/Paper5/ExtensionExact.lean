import Paper5.ProbTarget

/-!
# Minimal extensions for exact groups (Proposition 13)

An integer-charge amenable factor supplies the probability fields.
The intermediate space need not be compact. Compactness is used
after rounding, where the loss in each layer is at most twice its mesh.
-/

namespace Paper5.Insert
open Set Topology TopologicalSpace AmenableModel
variable {Γ B Z : Type} [Group Γ] [Countable Γ]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
  [CompactSpace B] [MetrizableSpace B] [ZeroDimensionalSpace B] [MulAction.IsMinimal Γ B]

variable [Infinite Γ] [Nonempty B] [TopologicalSpace Z] [MulAction Γ Z]
  [ContinuousConstSMul Γ Z] [Nonempty Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]

theorem minimal_extension_exact (hex : ExactGroup.{0,0} Γ)
    (hf : ∀ (g : Γ) (z : Z), g • z = z → g = 1)
    (hp : period Γ (B × Z) = period Γ B) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = period Γ B ∧ TopologicallyAmenable Γ X ∧
      (∃ p : C(X,B), ∀ (g : Γ) x, p (g • x) = g • p x) ∧
      ∀ (R : Type) [CommRing R] [Finite R],
        Charge Γ (B × Z) R → Nonempty (Charge Γ X R) := by
  obtain ⟨A,tA,hA,cA,mA,zA,aA,sA,⟨μ⟩,ha⟩ := exact_charge Γ hex
  obtain ⟨k,hk⟩ := ColorSpace.receives_free_action hf
  choose L tests scale b hb inside using Layer.from_action ha
  have kne (i : Index Γ) : (L i).K.Nonempty :=
    ⟨_, (inside i 1 one_pos (Classical.choice hA)).1 1⟩
  choose n v f prob near using fun i => (L i).net (kne i)
  let W := Target B n
  let seed : C((B × Z) × A, Source Γ B) :=
    ⟨fun x => ((x.1.1,k x.1.2),fun i => b i x.2),
      ((continuous_fst.comp continuous_fst).prodMk
        (k.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_pi fun i => (b i).continuous.comp continuous_snd)⟩
  have hseed (g : Γ) (x : (B × Z) × A) : seed (g • x) = g • seed x :=
    Prod.ext (Prod.ext rfl (hk g x.1.2)) (funext fun i => hb i g x.2)
  let π : C(W,B) := ⟨fun x => x.1.1,continuous_fst.comp continuous_fst⟩
  obtain ⟨X,hc,hn,incl,hm,hper,hq⟩ := realize (admiss (B := B) L)
    (fun _ g _ h i => (L i).invariant (h i) g)
    seed hseed (fun r hr x i => inside i r hr x.2)
    (roundMap f) (fun _ _ => rfl) (push L) π (fun _ _ => rfl) (μ.period_prod.trans hp)
  let _ : Nonempty X := hn.to_subtype
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hc.isCompact
  let _ : MetrizableSpace X := (Topology.IsEmbedding.subtypeVal (p := fun w => w ∈ X)).metrizableSpace
  have hfree : Paper1.IsFreeAction Γ X := fun g x e =>
    free g x.val.1 (congrArg (fun z : X => z.val.1) e)
  have hcan := StageLimit.cantor_of_free_minimal (Γ := Γ) (W := X) hfree
  exact ⟨X,inferInstance,hcan,inferInstance,inferInstance,hfree,hm,hper,
    amenable_target L tests scale v f prob near X incl,
    ⟨⟨fun x => π x.val,π.continuous.comp continuous_subtypeVal⟩,fun _ _ => rfl⟩,
    fun R _ _ ν => hq R (ν.withIntegerFactor μ)⟩

/-- Theorem D at infinite period. The exact-group refinement. -/
theorem theoremD_infinite_exact (Γ : Type) [Group Γ] [Countable Γ] [Infinite Γ]
    (hex : ExactGroup.{0,0} Γ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = 0 ∧ TopologicallyAmenable Γ X := by
  let _ : MulAction Γ Unit := { smul := fun _ x => x, one_smul := fun _ => rfl,
                                mul_smul := fun _ _ _ => rfl }
  let _ : ContinuousConstSMul Γ Unit := ⟨fun _ => continuous_id⟩
  let _ : MulAction.IsMinimal Γ Unit := ⟨fun x y => subset_closure ⟨1,Subsingleton.elim _ _⟩⟩
  obtain ⟨Z,t,hc,a,c,hf,⟨μ⟩⟩ := rational_free_charge Γ
  have h₀ : period Γ Unit = 0 :=
    (μ.push (Y := Unit) ⟨fun _ => (),continuous_const⟩ (fun _ _ => rfl)).infinite_period
  have h₁ : period Γ (Unit × Z) = 0 :=
    (μ.push ⟨fun z => ((),z), continuous_const.prodMk continuous_id⟩ (fun _ _ => rfl)).infinite_period
  obtain ⟨X,tX,hX,aX,cX,freeX,minX,hp,ha,_,_⟩ := minimal_extension_exact hex hf (h₁.trans h₀.symm)
  exact ⟨X,tX,hX,aX,cX,freeX,minX,hp.trans h₀,ha⟩

end Paper5.Insert
