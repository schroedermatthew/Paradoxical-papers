import Paper11.Swap
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Basic

/-!
# Paper 11: the space of swaps that carry one charge to another (Section 4.4)

The swaps of `A` and `B` that carry `κ` to `κ'` form a closed subset of the space of continuous maps with the uniform distance. So this space
is completely metrizable. A swap and its inverse are the same map, and therefore the distance controls both directions at once.
-/

namespace Paper11

open Set Function TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G] {κ κ' : Charge X G} {A B U V : Set X}

/-- The swaps of `A` and `B` that carry `κ` to `κ'`. -/
def SwapSpace (κ κ' : Charge X G) (A B : Set X) : Set C(X, X) := {τ | IsSwap A B τ ∧ Carries κ κ' A τ}

/-- The preimage of a clopen set depends in a locally constant way on the map. -/
theorem locallyConstant_preimage [CompactSpace X] (hU : IsClopen U) : IsLocallyConstant fun τ : C(X, X) => τ ⁻¹' U := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro τ
  have h1 : IsClopen (τ ⁻¹' U) := hU.preimage τ.continuous
  have h2 := (ContinuousMap.isOpen_setOfPred_mapsTo h1.1.isCompact hU.2 (Y := X)).mem_nhds (fun x hx => hx : MapsTo τ (τ ⁻¹' U) U)
  have h3 := (ContinuousMap.isOpen_setOfPred_mapsTo h1.compl.1.isCompact hU.compl.2 (Y := X)).mem_nhds
    (fun x hx => hx : MapsTo τ (τ ⁻¹' U)ᶜ Uᶜ)
  filter_upwards [h2, h3] with τ' h4 h5
  ext x
  exact ⟨fun hx => by_contra fun h => h5 h hx, fun hx => h4 hx⟩

/-- The space of swaps is closed under uniform limits. -/
theorem isClosed_swapSpace [CompactSpace X] [T2Space X] (hA : IsClosed A) (hB : IsClosed B) : IsClosed (SwapSpace κ κ' A B) := by
  have h1 : SwapSpace κ κ' A B = {τ : C(X, X) | ∀ x, τ (τ x) = x} ∩ {τ : C(X, X) | ∀ x ∈ A, τ x ∈ B} ∩ {τ : C(X, X) | ∀ x ∈ B, τ x ∈ A} ∩
      {τ : C(X, X) | ∀ x, x ∉ A → x ∉ B → τ x = x} ∩ {τ : C(X, X) | ∀ U ⊆ A, IsClopen U → κ' (τ ⁻¹' U) = κ U} := by
    ext τ
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨⟨⟨h1.invol, h1.left⟩, h1.right⟩, h1.off⟩, h2⟩, fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨τ.continuous, h1, h2, h3, h4⟩, h5⟩⟩
  rw [h1]
  have h2 : ∀ x : X, Continuous fun τ : C(X, X) => τ x := fun x => continuous_eval_const x
  have h3 : ∀ x : X, Continuous fun τ : C(X, X) => τ (τ x) := fun x => continuous_eval.comp (continuous_id.prodMk (h2 x))
  refine ((((?_ : IsClosed _).inter ?_).inter ?_).inter ?_).inter ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (h3 x) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => hB.preimage (h2 x)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => hA.preimage (h2 x)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (h2 x) continuous_const
  · simp only [ofPred_forall]
    refine isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_iInter fun hU => ?_
    exact ((locallyConstant_preimage hU).comp fun W => κ' W).isClosed_fiber (κ U)

/-- The space of swaps is completely metrizable. -/
theorem isCompletelyMetrizable_swapSpace [CompactSpace X] [MetrizableSpace X] (hA : IsClosed A) (hB : IsClosed B) :
    IsCompletelyMetrizableSpace (SwapSpace κ κ' A B) := by
  let : MetricSpace X := metrizableSpaceMetric X
  have h1 : CompleteSpace (SwapSpace κ κ' A B) := (isClosed_swapSpace hA hB).completeSpace_coe
  infer_instance

/-! ### Changing a swap on an invariant part -/

open Classical in
/-- The part of a swap over a set. -/
noncomputable def restr (W : Set X) (τ : X → X) : X → X := fun x => if x ∈ W then τ x else x

theorem restr_of_mem {W : Set X} {τ : X → X} {x : X} (h : x ∈ W) : restr W τ x = τ x := ite_eq_left h
theorem restr_of_notMem {W : Set X} {τ : X → X} {x : X} (h : x ∉ W) : restr W τ x = x := ite_eq_right h

theorem continuous_restr {W : Set X} (hW : IsClopen W) {τ : X → X} (hτ : Continuous τ) : Continuous (restr W τ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ W
  · exact hτ.continuousAt.congr (by filter_upwards [hW.2.mem_nhds hx] with y hy using (restr_of_mem hy).symm)
  · exact continuousAt_id.congr (by filter_upwards [hW.compl.2.mem_nhds hx] with y hy using (restr_of_notMem hy).symm)

theorem IsSwap.restr {τ : X → X} (h : IsSwap A B τ) (hUc : IsClopen U) :
    IsSwap U (τ ⁻¹' U) (restr (U ∪ τ ⁻¹' U) τ) := by
  have h1 : ∀ x ∈ U, τ x ∈ τ ⁻¹' U := fun x hx => by rw [mem_preimage, h.invol]; exact hx
  have h2 : ∀ x, x ∈ U ∪ τ ⁻¹' U → τ x ∈ U ∪ τ ⁻¹' U := fun x hx => hx.elim (fun h' => Or.inr (h1 x h')) Or.inl
  refine ⟨continuous_restr (hUc.union (hUc.preimage h.cont)) h.cont, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_⟩
  · by_cases hx : x ∈ U ∪ τ ⁻¹' U
    · rw [restr_of_mem hx, restr_of_mem (h2 x hx), h.invol]
    · rw [restr_of_notMem hx, restr_of_notMem hx]
  · rw [restr_of_mem (Or.inl hx)]; exact h1 x hx
  · rw [restr_of_mem (Or.inr hx)]; exact hx
  · exact restr_of_notMem fun h' => h'.elim hx hx'

theorem Carries.restr {τ : X → X} (h : Carries κ κ' A τ) (hU : U ⊆ A) :
    Carries κ κ' U (restr (U ∪ τ ⁻¹' U) τ) := fun W hW hWc => by
  rw [← h W (hW.trans hU) hWc]
  congr 1
  ext x
  by_cases hx : x ∈ U ∪ τ ⁻¹' U
  · rw [mem_preimage, restr_of_mem hx]; rfl
  · rw [mem_preimage, restr_of_notMem hx]
    exact ⟨fun h' => absurd (Or.inl (hW h')) hx, fun h' => absurd (Or.inr (hW h')) hx⟩

/-- A swap can be changed over a clopen subset of `A`, keeping the images of the clopen subsets that are contained in it or disjoint from it. -/
theorem exists_replace {τ σ : X → X} (h : IsSwap A B τ) (hc : Carries κ κ' A τ) (hA : IsClopen A) (hd : Disjoint A B) (hU : U ⊆ A)
    (hUc : IsClopen U) (hσ : IsSwap U (τ ⁻¹' U) σ) (hσc : Carries κ κ' U σ) :
    ∃ τ', IsSwap A B τ' ∧ Carries κ κ' A τ' ∧ (∀ x ∈ U ∪ τ ⁻¹' U, τ' x = σ x) ∧ ∀ x, x ∉ U ∪ τ ⁻¹' U → τ' x = τ x := by
  let P : Bool → Set X := fun b => bif b then U else A \ U
  let S : Bool → X → X := fun b => bif b then σ else restr ((A \ U) ∪ τ ⁻¹' (A \ U)) τ
  have hP : ∀ b, IsClopen (P b) := by rintro (_ | _); exacts [hA.diff hUc, hUc]
  have hPA : ∀ b, P b ⊆ A := by rintro (_ | _); exacts [sdiff_subset, hU]
  have hPB : ∀ b, τ ⁻¹' P b ⊆ B := fun b => h.preimage_subset (hPA b)
  have hS : ∀ b, IsSwap (P b) (τ ⁻¹' P b) (S b) := by rintro (_ | _); exacts [h.restr (hA.diff hUc), hσ]
  have hSc : ∀ b, Carries κ κ' (P b) (S b) := by rintro (_ | _); exacts [hc.restr sdiff_subset, hσc]
  have hPd : Pairwise (Disjoint on P) := by
    rintro (_ | _) (_ | _) hb
    · exact absurd rfl hb
    · exact disjoint_sdiff_left
    · exact disjoint_sdiff_right
    · exact absurd rfl hb
  have hdis : Pairwise (Disjoint on fun b => P b ∪ τ ⁻¹' P b) := fun b b' hb => by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hPd hb, hd.mono (hPA b) (hPB b')⟩, disjoint_union_right.2 ⟨?_, (hPd hb).preimage τ⟩⟩
    exact (hd.mono (hPA b') (hPB b)).symm
  obtain ⟨τ', h1, h2⟩ := IsSwap.glue hP (fun b => (hP b).preimage h.cont) hdis hS
  have h3 := Carries.glue hP hdis h1 hS h2 hSc
  have h4 : ⋃ b, P b = A := by
    rw [← union_sdiff_cancel hU, union_eq_iUnion]
  have h5 : ⋃ b, τ ⁻¹' P b = B := by rw [← preimage_iUnion, h4, h.preimage_left]
  rw [h4] at h1 h3
  rw [h5] at h1
  refine ⟨τ', h1, h3, fun x hx => h2 true x hx, fun x hx => ?_⟩
  by_cases hx' : x ∈ (A \ U) ∪ τ ⁻¹' (A \ U)
  · rw [h2 false x hx']
    exact restr_of_mem hx'
  · have hxA : x ∉ A := fun h' => hx' (Or.inl ⟨h', fun h'' => hx (Or.inl h'')⟩)
    have hxB : x ∉ B := fun h' => hx' (Or.inr ⟨h.right x h', fun h'' => hx (Or.inr h'')⟩)
    rw [h1.off x hxA hxB, h.off x hxA hxB]

/-- For every neighborhood of a swap `τ` there is a local smallness property of sets with the following effect. If the cells of a partition of
`A` have this property, then every swap that takes every cell to the same set as `τ` lies in the neighborhood. -/
theorem exists_small_cells [CompactSpace X] [MetrizableSpace X] (τ : SwapSpace κ κ' A B) {N : Set (SwapSpace κ κ' A B)} (hN : N ∈ nhds τ) :
    ∃ p : Set X → Prop, (∀ U V, U ⊆ V → p V → p U) ∧ (∀ x, ∃ O, IsOpen O ∧ x ∈ O ∧ p O) ∧
      ∀ {ι : Type*} (P : ι → Set X), ⋃ i, P i = A → (∀ i, p (P i)) →
        ∀ θ : SwapSpace κ κ' A B, (∀ i, θ.1 ⁻¹' P i = τ.1 ⁻¹' P i) → θ ∈ N := by
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨ε, hε, hN'⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨fun O => ∀ x ∈ O, ∀ y ∈ O, dist x y < ε / 2 ∧ dist (τ.1 x) (τ.1 y) < ε / 2, fun U V hUV h x hx y hy => h x (hUV hx) y (hUV hy),
    fun x => ?_, fun P hP hp θ hθ => hN' ?_⟩
  · have h0 : 0 < ε / 4 := by positivity
    refine ⟨Metric.ball x (ε / 4) ∩ τ.1 ⁻¹' Metric.ball (τ.1 x) (ε / 4), Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage τ.1.continuous),
      ⟨Metric.mem_ball_self h0, Metric.mem_ball_self h0⟩, fun y hy z hz => ⟨?_, ?_⟩⟩
    · have h1 : dist y x < ε / 4 := hy.1
      have h2 : dist z x < ε / 4 := hz.1
      linarith [dist_triangle_right y z x]
    · have h1 : dist (τ.1 y) (τ.1 x) < ε / 4 := hy.2
      have h2 : dist (τ.1 z) (τ.1 x) < ε / 4 := hz.2
      linarith [dist_triangle_right (τ.1 y) (τ.1 z) (τ.1 x)]
  · rw [Metric.mem_ball, Subtype.dist_eq]
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (by linarith : (0 : ℝ) ≤ ε / 2)).2 fun x => ?_) (by linarith : ε / 2 < ε)
    by_cases hxA : x ∈ A
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hP.symm ▸ hxA : x ∈ ⋃ i, P i)
      -- the image of `x` is the image under `τ` of a point of the same cell
      have h1 : θ.1 x ∈ τ.1 ⁻¹' P i := by
        rw [← hθ i, mem_preimage, θ.2.1.invol]; exact hi
      have h2 := (hp i _ h1 x hi).2
      rw [τ.2.1.invol] at h2
      exact h2.le
    by_cases hxB : x ∈ B
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hP.symm ▸ τ.2.1.right x hxB : τ.1 x ∈ ⋃ i, P i)
      have h1 : θ.1 x ∈ P i := by
        have h2 : x ∈ θ.1 ⁻¹' P i := by rw [hθ i]; exact hi
        exact h2
      exact (hp i _ h1 _ hi).1.le
    · rw [θ.2.1.off x hxA hxB, τ.2.1.off x hxA hxB, dist_self]; linarith

end Paper11
