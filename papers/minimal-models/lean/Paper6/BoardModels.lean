import Paper6.BoardTest
import Paper6.MarkedModels

/-! # The common diagram on the compact array (§§6–8)

The only period input beyond the individual row equations is (19) on
the projections of these same finite stages. -/

noncomputable section
namespace Paper6
open Classical Function Set Topology TopologicalSpace Paper5 Paper1
open Paper5.Reduction Paper5.Reduction.Shapes

/-- The existential conclusion of Theorem B. The diagram records the
common source of the coordinate projections and all deletion maps. -/
def FamilyModels (Γ : Type) [Group Γ] : Prop :=
  ∃ (R : Type) (_ : TopologicalSpace R) (_ : MulAction Γ R) (_ : ContinuousConstSMul Γ R)
    (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MulAction Γ Y)
    (L : Rows → Type) (_ : ∀ I, TopologicalSpace (L I))
    (_ : ∀ I, MetrizableSpace (L I)) (_ : ∀ I, ZeroDimensionalSpace (L I)) (_ : ∀ I, MeasurableSpace (L I))
    (_ : ∀ I, BorelSpace (L I)) (_ : ∀ I, MulAction Γ (L I)) (_ : ∀ I, ContinuousConstSMul Γ (L I))
    (p : Diagram Y L) (π : ∀ I, C(L I,R)), p.Realizes π Γ ∧
    (∀ I (g : Γ) y, p.q I (g • y) = g • p.q I y) ∧
    (∀ I J (h : J ⊆ I) x, π J (p.drop h x) = π I x) ∧
    p.CanSplice ∧ p.VariableRows ∧
    ∀ I J r, (∃! x, π I x = r) ↔ (∃! x, π J x = r)

namespace Board
open EdgeValues
variable {Γ B : Type} [Group Γ] [Countable Γ] [Infinite Γ] [TopologicalSpace B]
  [CompactSpace B] [MetrizableSpace B] [ZeroDimensionalSpace B]
  [MulAction Γ B] [ContinuousConstSMul Γ B] [MulAction.IsMinimal Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {Y : ℕ → SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}

private theorem standard (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] : StandardBorelSpace Z := by
  let _ := metrizableSpaceMetric Z
  infer_instance

omit [Infinite Γ] [CompactSpace B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
    [MulAction.IsMinimal Γ B] in
theorem metric_model (X : SubMulAction Γ P.space) (I : Rows) : MetrizableSpace (model X I) := by
  let _ : ∀ k : I, MetricSpace (Track Γ (Ltr F (ix k.val))) :=
    fun _ => metrizableSpaceMetric _
  let _ : MetrizableSpace (∀ k : I, Track Γ (Ltr F (ix k.val))) := inferInstance
  let _ : MetrizableSpace (View Γ B F I) := metrizableSpace_prod
  exact IsEmbedding.subtypeVal.metrizableSpace

theorem full_models [Nonempty X] [CompactSpace X]
    (hf : IsFreeAction Γ B) (none : ¬HasInvariantProbability Γ B)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B)
    (inf : period Γ B = 0) (tr : Transport H) (mv : Moves H) (fill : Filler H)
    (hist : ∀ n, H.History J E w t n)
    (stage : ∀ n, (Y n : Set P.space) = H.stage J E w n)
    (cl : ∀ n, IsClosed (Y n : Set P.space)) (dec : ∀ n, (Y (n+1) : Set P.space) ⊆ Y n)
    (s : MarkStages D J E P.readings Y t)
    (lim : (X : Set P.space) = ⋂ n, (Y n : Set P.space))
    (row : ∀ I : Rows, ∀ k ∈ I, period Γ (model X I) ∣ k.val)
    (test : ∀ I : Finset ℕ+, I.Nonempty → ∀ n, (∀ k ∈ I, k.val ≤ n) → Test19 (Y n) I) :
    FamilyModels Γ ∧ Simultaneous Γ := by
  let _ : MetrizableSpace (marked X) := IsEmbedding.subtypeVal.metrizableSpace
  let _ : BaireSpace (marked X) := BaireSpace.of_t2Space_locallyCompactSpace
  let _ : ∀ I, MetrizableSpace (model X I) := metric_model X
  let _ : ∀ I, ZeroDimensionalSpace (model X I) := fun _ =>
    instZeroDimensionalSpaceOfT2SpaceOfTotallyDisconnectedSpaceOfWeaklyLocallyCompactSpace
  let _ : MeasurableSpace (marked X) := borel _
  let _ : BorelSpace (marked X) := ⟨rfl⟩
  let _ : ∀ I, MeasurableSpace (model X I) := fun _ => borel _
  let _ : ∀ I, BorelSpace (model X I) := fun _ => ⟨rfl⟩
  have L : Limit D J E w X := by
    unfold Limit
    rw [lim]
    congr 1
    funext n
    rw [stage]
    unfold MarkSetup.stage MarkSetup.pattern
    rw [tr.copy]
    rfl
  let _ : MulAction.IsMinimal Γ X := s.minimal lim P.obs
  have bd := finite_bound tr fill hf inf hist stage cl dec lim test
  have same (x y : X) (e : toMarked X x = toMarked X y) :
      P.readings.base x.val = P.readings.base y.val :=
    congrArg (fun z : marked X => z.val.1) e
  obtain ⟨each,_,_,inv,unique⟩ := s.common_locus lim P.eq_row P.obs (toMarked X)
    (toMarked_onto X) (M X) (fun _ => rfl) (fun i v => (M_clopen X i v).isOpen) (M_shift X) same
  obtain ⟨⟨a⟩,two⟩ := fill.limit tr L hist hf
  obtain ⟨x,ext⟩ := exterior mv hist stage cl dec lim
  have vary := L.vary x (fun k => two (toMarked X x) k (ext k))
  let _ : StandardBorelSpace (marked X) := standard _
  let _ : ∀ I, StandardBorelSpace (model X I) := fun I => standard _
  have eqv (g : Γ) z : baseMap X (g • z) = g • baseMap X z := rfl
  obtain ⟨b,c⟩ := (family X).theoremB_of_diagram (forget X) (project_shift X) (toMarked X)
    (pi_project X) (toMarked_onto X) (fun _ _ => rfl)
    (factor_free hf _ eqv) (fun h => none (h.push _ eqv))
    (fun ex => (amen ex).lift _ eqv) row bd (fun I => L.iso a I) (protectedSites J (M X))
    (fun i => (each i).1) (fun i => (each i).2) inv unique vary L.splice
  refine ⟨⟨marked X,inferInstance,inferInstance,inferInstance,X,inferInstance,inferInstance,
    inferInstance,fun I => model X I,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,family X,forget X,
    b,project_shift X,?_,L.splice,vary,?_⟩,c⟩
  · intro I K sub z
    obtain ⟨y,rfl⟩ := (family X).onto I z
    rw [(family X).drop_q sub, pi_project, pi_project]
  · intro I K r
    rw [L.singleton I r, L.singleton K r]

variable [Nonempty B] [Nonempty P.space]

/-- Choose all witnesses and stages, allowing the radius enlargements
of Case I. Q records the extra information kept at each stage. -/
theorem build_extra (hf : IsFreeAction Γ B) (none : ¬HasInvariantProbability Γ B)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B)
    (inf : period Γ B = 0) (tr : Transport H) (mv : Moves H) (fill : Filler H)
    (row : ∀ X : SubMulAction Γ P.space, ∀ I : Rows, ∀ k ∈ I, period Γ (model X I) ∣ k.val)
    (Q : (ℕ → Shape Γ) → (ℕ → Set B) → (ℕ → P.space) → ℕ → Prop)
    (extra : ∀ t, H.Extra t Q)
    (test : ∀ {J E w t n} {X : SubMulAction Γ P.space}, H.History J E w t n →
      Q J E w n → (X : Set P.space) = H.stage J E w n → ∀ I : Finset ℕ+, I.Nonempty →
      (∀ k ∈ I, k.val ≤ n) → Test19 X I) : FamilyModels Γ ∧ Simultaneous Γ := by
  obtain ⟨t,rep⟩ := Test.schedule (Γ := Γ) (B := B)
  obtain ⟨J,E,w,hist,data⟩ := H.histories_extra t hf (fill.finite tr) (fun _ _ => rfl) (extra t)
  obtain ⟨Y,X,stage,cl,dec,s,lim,cx,ne,_⟩ :=
    MarkSetup.limit hist rep (fun _ _ => rfl) P.eq_mark P.cm P.obs
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp cx.isCompact
  let _ : Nonempty X := ne.to_subtype
  exact full_models hf none amen inf tr mv fill hist stage cl dec s lim (row X)
    (fun I hi n le => test (hist n) (data n) (stage n) I hi le)

/-- The case with no extra induction hypothesis, used in §10. -/
theorem build_models (hf : IsFreeAction Γ B) (none : ¬HasInvariantProbability Γ B)
    (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B)
    (inf : period Γ B = 0) (tr : Transport H) (mv : Moves H) (fill : Filler H)
    (row : ∀ X : SubMulAction Γ P.space, ∀ I : Rows, ∀ k ∈ I, period Γ (model X I) ∣ k.val)
    (test : ∀ {J E w t n} {X : SubMulAction Γ P.space}, H.History J E w t n →
      (X : Set P.space) = H.stage J E w n → ∀ I : Finset ℕ+, I.Nonempty →
      (∀ k ∈ I, k.val ≤ n) → Test19 X I) : FamilyModels Γ ∧ Simultaneous Γ := by
  refine build_extra hf none amen inf tr mv fill row (fun _ _ _ _ => True) ?_
    (fun h _ => test h)
  intro t
  constructor
  · intros; trivial
  · intros; trivial
  · exact fun J _ _ _ h _ => ⟨J,fun _ _ => rfl,h,trivial⟩

end Board
end Paper6
