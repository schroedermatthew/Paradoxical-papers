import Paper5.ChargeRefinement

/-! # Product and coinduced charges (§4.1, Lemma 3)

The value on a clopen set is the sum over any finite disjoint
box partition. For invariance it suffices to check the boxes.
-/

noncomputable section

namespace Paper5
open scoped Classical
open Function Topology

variable {T : Type*} {X : T → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, CompactSpace (X i)] {Γ Δ R : Type*} [CommRing R] [Group Γ] [Group Δ]
  [∀ i, MulAction Δ (X i)] [∀ i, ContinuousConstSMul Δ (X i)]

namespace ProductCharge

variable (μ : ∀ i, Charge Δ (X i) R)

open TopologicalSpace
variable [∀ i, Nonempty (X i)]

/-- The image version used in the statement in §4. -/
theorem invariant_image (e : (∀ i, X i) ≃ₜ (∀ i, X i))
    (he : ∀ b : Box X, ∃ c : Box X, e '' (b.region : Set _) = (c.region : Set _) ∧
      c.weight μ = b.weight μ) (W : Clopens (∀ i, X i)) :
    gridValue μ (inverseImage e.symm W) = gridValue μ W := by
  apply invariant μ
  intro b
  obtain ⟨c, h, v⟩ := he b
  refine ⟨c, ?_, v⟩
  apply Clopens.ext
  rw [← h]
  ext x
  exact ⟨fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩,
    by rintro ⟨y,hy,rfl⟩; change e.symm (e y) ∈ b.region; rwa [e.symm_apply_apply]⟩

/-- Invariance is needed only on boxes. -/
def fromBoxes [MulAction Γ (∀ i, X i)] [ContinuousConstSMul Γ (∀ i, X i)]
    (h : ∀ (g : Γ) (b : Box X), ∃ c : Box X,
      inverseImage (Homeomorph.smul g) b.region = c.region ∧ c.weight μ = b.weight μ) :
    ClopenCharge Γ (∀ i, X i) R where
  val W := gridValue μ W
  unit := by
    let B : Box X := ⟨∅,fun _ => ⊤⟩
    have e : B.region = ⊤ := by
      apply SetLike.ext
      intro x
      rw [Box.mem]
      exact iff_of_true (by simp [B]) trivial
    rw [← e, grid_box]
    exact Finset.prod_empty
  add := grid_add μ
  inv g W := invariant μ (Homeomorph.smul g) (h g) W

end ProductCharge

open ProductCharge TopologicalSpace

/-- The product charge of Lemma 3(a). -/
def Charge.productValue [∀ i, Nonempty (X i)] (μ : ∀ i, Charge Δ (X i) R) :
    Charge Δ (∀ i, X i) R := by
  refine (fromBoxes μ fun g b => ?_).toCharge
  let U (i : T) : Clopens (X i) :=
    ⟨(g • ·) ⁻¹' (b.side i : Set _), (b.side i).isClopen.preimage (continuous_const_smul g)⟩
  refine ⟨⟨b.support,U⟩, ?_, ?_⟩
  · apply SetLike.ext
    intro x
    change g • x ∈ b.region ↔ _
    rw [Box.mem, Box.mem]
    rfl
  · exact Finset.prod_congr rfl fun i _ => (μ i).toClopen.inv g (b.side i)

/-- The clopen values in Lemma 3(a) are exactly the finite grid sums of §4.1. -/
theorem Charge.product_grid [∀ i, Nonempty (X i)] (μ : ∀ i, Charge Δ (X i) R)
    {W : Clopens (∀ i, X i)} {ι : Type*} [Fintype ι] {B : ι → Box X}
    (p : Partitions W B) : (Charge.productValue μ).toClopen.val W = ∑ a, (B a).weight μ := by
  change (Charge.productValue μ).val (charFn W) = _
  unfold Charge.productValue
  rw [ClopenCharge.charFn_integral]
  exact grid_sum μ p

/-- The value on a single box is the product of the prescribed side values. -/
theorem Charge.product_box [∀ i, Nonempty (X i)] (μ : ∀ i, Charge Δ (X i) R) (b : Box X) :
    (Charge.productValue μ).toClopen.val b.region = b.weight μ := by
  change (Charge.productValue μ).val (charFn b.region) = _
  unfold Charge.productValue
  rw [ClopenCharge.charFn_integral]
  exact grid_box μ b

/-- Every homeomorphism sending boxes to boxes of the same value preserves
the clopen charge. The image of W is written as its preimage under the inverse. -/
theorem Charge.product_invariant [∀ i, Nonempty (X i)] (μ : ∀ i, Charge Δ (X i) R)
    (e : (∀ i, X i) ≃ₜ (∀ i, X i))
    (he : ∀ b : Box X, ∃ c : Box X, e '' (b.region : Set _) = (c.region : Set _) ∧
      c.weight μ = b.weight μ) (W : Clopens (∀ i, X i)) :
    (Charge.productValue μ).toClopen.val (inverseImage e.symm W) =
      (Charge.productValue μ).toClopen.val W := by
  change (Charge.productValue μ).val (charFn (inverseImage e.symm W)) =
    (Charge.productValue μ).val (charFn W)
  unfold Charge.productValue
  rw [ClopenCharge.charFn_integral, ClopenCharge.charFn_integral]
  exact invariant_image μ e he W

/-- Lemma 3(a) with the printed hypotheses and charges on clopens. -/
theorem lemma3a_printed [Countable Δ] [Countable T] [∀ i, Nonempty (X i)]
    [∀ i, MetrizableSpace (X i)] [∀ i, TotallyDisconnectedSpace (X i)]
    (h : ∀ i, Nonempty (ClopenCharge Δ (X i) R)) :
    Nonempty (ClopenCharge Δ (∀ i, X i) R) :=
  ⟨(Charge.productValue (fun i => (Classical.choice (h i)).toCharge)).toClopen⟩

/-- Lemma 3(a). The proof allows arbitrary products. -/
theorem Charge.product [∀ i, Nonempty (X i)] (μ : ∀ i, Charge Δ (X i) R) :
    Nonempty (Charge Δ (∀ i, X i) R) := by
  exact ⟨Charge.productValue μ⟩

/-- The charge for an action permuting the factors up to elements of Δ. -/
def Charge.permutedValue {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MulAction Δ X] [ContinuousConstSMul Δ X]
    [MulAction Γ (T → X)] [ContinuousConstSMul Γ (T → X)]
    (μ : Charge Δ X R)
    (h : ∀ g : Γ, ∃ (σ : Equiv.Perm T) (d : T → Δ), ∀ (x : T → X) i,
      (g • x) i = d i • x (σ i)) :
    Charge Γ (T → X) R := by
  refine (fromBoxes (X := fun _ : T => X) (fun _ => μ) fun g b => ?_).toCharge
  obtain ⟨σ, d, he⟩ := h g
  let U (j : T) : Clopens X :=
    ⟨(d (σ.symm j) • ·) ⁻¹' (b.side (σ.symm j) : Set _),
      (b.side (σ.symm j)).isClopen.preimage (continuous_const_smul _)⟩
  refine ⟨⟨b.support.map σ.toEmbedding, U⟩, ?_, ?_⟩
  · apply SetLike.ext
    intro x
    change g • x ∈ b.region ↔ _
    rw [Box.mem, Box.mem]
    have hu (i : T) : x (σ i) ∈ U (σ i) ↔ (g • x) i ∈ b.side i := by
      change d (σ.symm (σ i)) • x (σ i) ∈ b.side (σ.symm (σ i)) ↔ _
      rw [σ.symm_apply_apply, he]
    constructor
    · intro t j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact (hu i).mpr (t _ hi)
    · intro t i hi
      exact (hu i).mp (t _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
  · change ∏ j ∈ b.support.map σ.toEmbedding, μ.toClopen.val (U j) = _
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    change μ.toClopen.val (U (σ i)) = _
    simp only [U, σ.symm_apply_apply]
    exact μ.toClopen.inv (d i) (b.side i)

/-- The coordinate form of Lemma 3(b). -/
theorem Charge.permuted {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MulAction Δ X] [ContinuousConstSMul Δ X]
    [MulAction Γ (T → X)] [ContinuousConstSMul Γ (T → X)]
    (μ : Charge Δ X R)
    (h : ∀ g : Γ, ∃ (σ : Equiv.Perm T) (d : T → Δ), ∀ (x : T → X) i,
      (g • x) i = d i • x (σ i)) :
    Nonempty (Charge Γ (T → X) R) := by
  exact ⟨Charge.permutedValue μ h⟩

end Paper5
