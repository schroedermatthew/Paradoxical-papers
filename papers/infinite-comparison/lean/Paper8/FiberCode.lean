import Mathlib.Topology.Metrizable.Urysohn
import Paper8.FiberModels

/-! §8.3, Lemma 8. Build a binary model from a sequence separating
points by strict opposite signs. We allow either bit at a zero.
This closed relation contains the graph closure and still gives
singleton fibers at all points needed in the proof. -/

open Set TopologicalSpace
namespace Paper8.Fiber
variable {H P : Type} [Group H] [MetricSpace P] [MulAction H P]
    [ContinuousConstSMul H P] (f : ℕ → C(P,ℝ))

private def code (r : ℝ) (b : Bool) : Prop := (r ≤ 0 ∧ b = false) ∨ (0 ≤ r ∧ b = true)

private def bits (H : Type) [Group H] [MulAction H P] :
    Set (P × (H × ℕ → Bool)) :=
  {z | ∀ a, code (f a.2 (a.1 • z.1)) (z.2 a)}

private theorem closed_bits : IsClosed (bits f H) := by
  simp only [bits, ofPred_forall]
  apply isClosed_iInter
  intro a
  have h : Continuous fun z : P × (H × ℕ → Bool) => f a.2 (a.1 • z.1) :=
    (f _).continuous.comp ((continuous_const_smul _).comp continuous_fst)
  have k : Continuous fun z : P × (H × ℕ → Bool) => z.2 a :=
    (continuous_apply a).comp continuous_snd
  exact ((isClosed_le h continuous_const).inter (isClosed_eq k continuous_const)).union
    ((isClosed_le continuous_const h).inter (isClosed_eq k continuous_const))

private def shift (g : H) (z : bits f H) : bits f H :=
  ⟨(g • z.val.1, fun a => z.val.2 (a.1 * g,a.2)),fun a => by
    change code (f a.2 (a.1 • g • z.val.1)) _
    rw [← mul_smul]
    exact z.property (a.1 * g,a.2)⟩

@[instance_reducible] private def shiftAction : MulAction H (bits f H) where
  smul := shift f
  one_smul z := by
    apply Subtype.ext
    exact Prod.ext (one_smul _ _)
      (funext fun a => congrArg z.val.2 (Prod.ext (mul_one _) rfl))
  mul_smul g h z := by
    apply Subtype.ext
    exact Prod.ext (mul_smul _ _ _)
      (funext fun a => congrArg z.val.2 (Prod.ext (mul_assoc _ _ _).symm rfl))

private theorem shift_continuous (g : H) : Continuous (shift f g) := by
  apply Continuous.subtype_mk
  refine ((continuous_const_smul g).comp continuous_subtypeVal.fst).prodMk ?_
  exact continuous_pi fun a => (continuous_apply _).comp continuous_subtypeVal.snd

omit [ContinuousConstSMul H P] in
private theorem code_injective (sep : ∀ x y : P, x ≠ y → ∃ n, f n x < 0 ∧ 0 < f n y) :
    Function.Injective fun z : bits f H => z.val.2 := by
  intro x y he
  refine Subtype.ext (Prod.ext ?_ he)
  by_contra ne
  obtain ⟨n,hx,hy⟩ := sep _ _ ne
  have a := x.property (1,n)
  have b := y.property (1,n)
  simp only [code,one_smul,he,hx.le,hy.le,not_le.mpr hx,not_le.mpr hy,
    false_and,true_and,false_or,or_false] at a b
  exact Bool.false_ne_true (a.symm.trans b)

theorem binary_model [Countable H] [CompactSpace P]
    (sep : ∀ x y : P, x ≠ y → ∃ n, f n x < 0 ∧ 0 < f n y) :
    ∃ M : Model H P, ∀ x, (∀ h : H, ∀ n, f n (h • x) ≠ 0) → M.single x := by
  let : CompactSpace (bits f H) := isCompact_iff_compactSpace.mp (closed_bits f).isCompact
  let : MetricSpace (bits f H) := TopologicalSpace.metrizableSpaceMetric _
  let : TotallyDisconnectedSpace (bits f H) :=
    ⟨isTotallyDisconnected_of_image continuous_subtypeVal.snd.continuousOn
      (code_injective f sep) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let : MulAction H (bits f H) := shiftAction f
  let : ContinuousConstSMul H (bits f H) := ⟨shift_continuous f⟩
  let p (z : bits f H) := z.val.1
  have onto : Function.Surjective p := by
    intro x
    refine ⟨⟨(x,fun a => decide (0 ≤ f a.2 (a.1 • x))),fun a => ?_⟩,rfl⟩
    by_cases h : 0 ≤ f a.2 (a.1 • x)
    · exact Or.inr ⟨h,decide_eq_true h⟩
    · exact Or.inl ⟨(not_le.mp h).le,decide_eq_false h⟩
  refine ⟨{ space := bits f H, proj := p, continuous := continuous_subtypeVal.fst, onto := onto, equiv := fun _ _ => rfl },?_⟩
  intro x hx
  change (p ⁻¹' {x}).Subsingleton
  intro y hy z hz
  change y.val.1 = x at hy
  change z.val.1 = x at hz
  refine Subtype.ext (Prod.ext (hy.trans hz.symm) (funext fun a => ?_))
  have h := y.property a
  have k := z.property a
  rw [hy] at h
  rw [hz] at k
  rcases h with h|h <;> rcases k with k|k
  · exact h.2.trans k.2.symm
  · exact (hx _ _ (le_antisymm h.1 k.1)).elim
  · exact (hx _ _ (le_antisymm k.1 h.1)).elim
  · exact h.2.trans k.2.symm

end Paper8.Fiber
