import Paper6.BaseTail
import Paper5.ReductionTheorem
import Paper6.BaseRound

/-! # The minimal base of §3 -/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert Paper5.AmenableModel
variable {Γ I : Type} [Group Γ] [Fintype I]

def liftInput : C(Inputs Γ I,Source Γ (Rounded Γ I)) :=
  ⟨fun x => ((encode x.1.1,x.1.2),x.2),
    ((encode.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd⟩

/-- §§3.1–3.4. The subgroup condition, the period of every product and the
optional amenability conclusion hold for the same minimal Cantor action. -/
theorem minimal_base [Countable Γ] (H : Subgroup Γ) (hH : ¬Paper1.IsAmenable H) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : MetrizableSpace W)
      (_ : ZeroDimensionalSpace W) (_ : MulAction Γ W) (_ : ContinuousConstSMul Γ W)
      (X : SubMulAction Γ W) (Y : ℕ → SubMulAction Γ W),
      Paper1.IsFreeAction Γ W ∧ (∀ n, IsClosed (Y n : Set W)) ∧
      (∀ n, (Y (n+1) : Set W) ⊆ (Y n : Set W)) ∧
      (X : Set W) = ⋂ n, (Y n : Set W) ∧
      Paper1.IsCantor X ∧ Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      ¬HasInvariantProbability H X ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X) ∧
      period Γ X = 0 ∧ Preserves Γ X ∧
      ∀ n, period Γ (Y n) = 0 ∧ Preserves Γ (Y n) ∧ FiniteChanges Γ (Y n) := by
  have : Infinite H := Reduction.infinite hH
  have : Infinite Γ := Infinite.of_injective H.subtype H.subtype_injective
  obtain ⟨J,_,s,A,_,_,_,_,_,μ,f,hf,hp⟩ := seed H hH
  obtain ⟨K,_,_,_,_,_,ν,L,b,hb,inside,tests⟩ := layers μ
  have hK (i : Index Γ) : (L i).K.Nonempty :=
    ⟨_, (inside i 1 one_pos (Classical.arbitrary K)).1 1⟩
  choose n v a prob near using fun i => (L i).net (hK i)
  let W := Target (Rounded Γ J) n
  let _ : CompactSpace W := inferInstanceAs (CompactSpace (Target (Rounded Γ J) n))
  let _ : MetrizableSpace W := inferInstanceAs (MetrizableSpace (Target (Rounded Γ J) n))
  let _ : TotallyDisconnectedSpace W :=
    inferInstanceAs (TotallyDisconnectedSpace (Target (Rounded Γ J) n))
  let S := fun i => (s i : Γ)
  let init : C(Inputs Γ J,W) := (roundMap a).comp liftInput
  have inv (r : ℝ) (g : Γ) (x : Inputs Γ J) (h : x ∈ valid S L r) :
      g • x ∈ valid S L r := ⟨h.1.shift g,fun i => (L i).invariant (h.2 i) g⟩
  have hs := seeds μ ν S f hf hp L b hb inside
  obtain ⟨X,Y,hc,hd,hl,hn,hX,hm,h0,px,py⟩ :=
    construct (valid S L) inv hs (returns S L) init (fun _ _ => rfl)
  have hin : (X : Set W) ⊆ closure (init '' valid S L 1) := by
    rw [hl,← h0]
    exact iInter_subset _ 0
  let _ : Nonempty X := hn.to_subtype
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hX.isCompact
  let _ : MetrizableSpace X := (Topology.IsEmbedding.subtypeVal (p := fun w => w ∈ X)).metrizableSpace
  have free : Paper1.IsFreeAction Γ W :=
    fun g x e => ColorSpace.free g x.1.2 (congrArg (fun z : W => z.1.2) e)
  have fr : Paper1.IsFreeAction Γ X :=
    fun g x e => free g x.val (congrArg Subtype.val e)
  have cant := StageLimit.cantor_of_free_minimal (Γ := Γ) (W := X) fr
  refine ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    X,Y,free,hc,hd,hl,cant,fr,hm,?_,?_,px.infinite,px,?_⟩
  · let π : C(W,Rounded Γ J) := ⟨fun x => x.1.1,continuous_fst.comp continuous_fst⟩
    apply no_probability s (X := X) ⟨fun x => π x.val,π.continuous.comp continuous_subtypeVal⟩
      (fun _ _ => rfl)
    intro x
    change π x.val ∈ closure (encode '' {u | Good S 1 u})
    refine map_mem_closure π.continuous (hin x.property) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.1.1,hz.1,rfl⟩
  · intro h
    apply amenable_target L (tests h).1 (tests h).2 v a prob near X
    refine hin.trans (closure_mono ?_)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨liftInput z,hz.2,rfl⟩
  · intro t
    obtain ⟨p,i,e⟩ := py t
    exact ⟨p.infinite,p,changes hs (Y t) i e⟩

end Paper6.Base
