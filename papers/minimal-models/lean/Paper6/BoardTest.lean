import Paper6.BoardMap

/-! # Projection through the decreasing stages (§§2.1, 8)

Intersect the compact sets of lifts in a single fiber. The finite
test then uses the same stages as the marking recursion. -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open Paper5 EdgeValues

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {Y : ℕ → SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}

theorem mono (I : Rows) {U V : SubMulAction Γ P.space}
    (h : (U : Set P.space) ⊆ V) :
    (model U I : Set (View Γ B F I)) ⊆ model V I := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h x.property⟩,rfl⟩

variable [CompactSpace B] [T2Space B]

theorem projected_limit (I : Rows) (cl : ∀ n, IsClosed (Y n : Set P.space))
    (dec : ∀ n, (Y (n+1) : Set P.space) ⊆ Y n)
    (lim : (X : Set P.space) = ⋂ n, (Y n : Set P.space)) :
    (model X I : Set (View Γ B F I)) = ⋂ n, (model (Y n) I : Set (View Γ B F I)) := by
  refine Subset.antisymm (subset_iInter fun n => mono I (by rw [lim]; exact iInter_subset _ n)) ?_
  intro z hz
  let p (y : P.space) : View Γ B F I :=
    (y.val.1,y.val.2.1,fun k => y.val.2.2 (ix k.val))
  have cp : Continuous p := continuous_subtypeVal.fst.prodMk
    (continuous_subtypeVal.snd.fst.prodMk (continuous_pi fun k =>
      (continuous_apply (ix k.val)).comp continuous_subtypeVal.snd.snd))
  let A (n) := (Y n : Set P.space) ∩ {y | p y = z}
  have ne (n) : (A n).Nonempty := by
    obtain ⟨x,hx⟩ := mem_iInter.mp hz n
    exact ⟨x.val,x.property,hx⟩
  obtain ⟨x,hx⟩ := exterior_point A (fun n => (cl n).inter (isClosed_eq cp continuous_const))
    (fun n => inter_subset_inter_left _ (dec n)) ne
  have h : x ∈ (X : Set P.space) := by rw [lim]; exact mem_iInter.mpr fun n => (hx n).1
  exact ⟨⟨x,h⟩,(hx 0).2⟩

variable [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]

def Test19 (X : SubMulAction Γ P.space) (F : Finset ℕ+) : Prop :=
  ∀ a : ℤ, a • (1 : C(model X F,ℤ)) ∈ differences Γ (model X F) → (rowGcd F : ℤ) ∣ a

/-- §8. Reduce to (19) at sufficiently large stages. The empty family
is handled by the explicit continuous section. -/
theorem finite_bound (tr : Transport H) (fill : Filler H) (hf : Paper1.IsFreeAction Γ B)
    (inf : period Γ B = 0) (hist : ∀ n, H.History J E w t n)
    (stage : ∀ n, (Y n : Set P.space) = H.stage J E w n)
    (cl : ∀ n, IsClosed (Y n : Set P.space)) (dec : ∀ n, (Y (n+1) : Set P.space) ⊆ Y n)
    (lim : (X : Set P.space) = ⋂ n, (Y n : Set P.space))
    (test : ∀ I : Finset ℕ+, I.Nonempty → ∀ n, (∀ k ∈ I, k.val ≤ n) → Test19 (Y n) I)
    (I : Finset ℕ+) : rowGcd I ∣ period Γ (model X I) := by
  have closed (n) : IsClosed (model (Y n) I : Set (View Γ B F I)) := by
    let _ : CompactSpace (Y n) := isCompact_iff_compactSpace.mp (cl n).isCompact
    exact (isCompact_range (view_cont (Y n) I)).isClosed
  refine finite_test_of_stages (fun n => model (Y n) I) closed (fun n => mono I (dec n))
    (projected_limit I cl dec lim) (ContinuousMap.id _) (fun _ _ => rfl) I ?_ (test I)
  rintro rfl n
  obtain ⟨u⟩ := choose_stage (hist n) tr hf
  have empty (L : Rows) (e : L = ∅) : period Γ (model (Y n) L) = 0 := by
    subst L
    exact u.empty_period tr fill (stage n) inf
  exact empty _ Finset.coe_empty

end Paper6.Board
