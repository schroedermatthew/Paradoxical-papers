import Paper3.Basic

/-!
# Paper 3, §6 & Appendix B.2: Clopen charges and minimal center Cantor space

1. Core `ClopenCharge X Γ` API (finitely additive maps on clopen subsets into an additive group
   `Γ`, filling property, point-mass subtraction, restriction, pushforward, disjoint-union sum,
   color-graph invariance).
2. **Appendix B.2** (`exists_minimal_center_space`): for any countable `ℚ`-vector space `Γ` and
   any prescribed total `total : Γ`, constructs a Cantor space `P` carrying a filling charge `μ`
   of total `total` and a minimal charge-preserving homeomorphism `L : P ≃ₜ P` with no periodic
   points.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Core clopen charge definitions (§6 & Appendix B) -/

/-- A clopen charge on a topological space `X` with values in an additive commutative group `Γ`:
a finitely additive function on clopen subsets of `X` (§6, Appendix B). -/
structure ClopenCharge (X : Type*) [TopologicalSpace X] (Γ : Type*) [AddCommGroup Γ] where
  val : {U : Set X // IsClopen U} → Γ
  empty : val ⟨∅, isClopen_empty⟩ = 0
  add_disjoint : ∀ U V : {S : Set X // IsClopen S}, Disjoint U.1 V.1 →
    val ⟨U.1 ∪ V.1, U.2.union V.2⟩ = val U + val V

namespace ClopenCharge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {Γ : Type*} [AddCommGroup Γ]

/-- Apply a charge to a clopen set `U` with proof `hU : IsClopen U`. -/
def eval (μ : ClopenCharge X Γ) (U : Set X) (hU : IsClopen U) : Γ :=
  μ.val ⟨U, hU⟩

/-- Total charge `μ(X)`. -/
def total (μ : ClopenCharge X Γ) : Γ :=
  μ.val ⟨Set.univ, isClopen_univ⟩

theorem val_congr (μ : ClopenCharge X Γ) {U V : {S : Set X // IsClopen S}} (h : U.1 = V.1) :
    μ.val U = μ.val V :=
  congrArg μ.val (Subtype.ext h)

theorem val_eq_of_eq (μ : ClopenCharge X Γ) {A B : Set X} (hA : IsClopen A) (hB : IsClopen B)
    (h : A = B) : μ.val ⟨A, hA⟩ = μ.val ⟨B, hB⟩ :=
  congrArg μ.val (Subtype.ext h)

theorem sdiff_eq (μ : ClopenCharge X Γ) {U V : {S : Set X // IsClopen S}} (hVU : V.1 ⊆ U.1) :
    μ.val ⟨U.1 \ V.1, U.2.diff V.2⟩ = μ.val U - μ.val V := by
  have hdisj : Disjoint V.1 (U.1 \ V.1) := disjoint_sdiff_self_right
  have hun : V.1 ∪ (U.1 \ V.1) = U.1 := Set.union_sdiff_cancel hVU
  have h := μ.add_disjoint V ⟨U.1 \ V.1, U.2.diff V.2⟩ hdisj
  rw [μ.val_eq_of_eq _ U.2 hun] at h
  exact eq_sub_of_add_eq' h.symm

theorem compl_eq (μ : ClopenCharge X Γ) (U : {S : Set X // IsClopen S}) :
    μ.val ⟨U.1ᶜ, U.2.compl⟩ = μ.total - μ.val U := by
  have h := μ.sdiff_eq (U := ⟨Set.univ, isClopen_univ⟩) (V := U) (Set.subset_univ _)
  unfold total
  rw [← h]
  exact μ.val_congr (by ext x; simp)

theorem sum_biUnion {ι : Type*} (μ : ClopenCharge X Γ) (s : Finset ι)
    (f : ι → {S : Set X // IsClopen S})
    (hdisj : Set.PairwiseDisjoint (s : Set ι) (fun i => (f i).1)) :
    μ.val ⟨⋃ i ∈ s, (f i).1,
      isClopen_biUnion_finset fun i _ => (f i).2⟩ = ∑ i ∈ s, μ.val (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [μ.val_eq_of_eq _ isClopen_empty (by simp), μ.empty, Finset.sum_empty]
  | insert a s ha ih =>
    have hdisj_s : Set.PairwiseDisjoint (s : Set ι) (fun i => (f i).1) :=
      hdisj.subset (Finset.subset_insert a s)
    have hdisj_a : Disjoint (f a).1 (⋃ i ∈ s, (f i).1) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hun : (⋃ i ∈ insert a s, (f i).1) = (f a).1 ∪ ⋃ i ∈ s, (f i).1 := by
      ext x; simp
    have hclop_s : IsClopen (⋃ i ∈ s, (f i).1) := isClopen_biUnion_finset fun i _ => (f i).2
    rw [μ.val_eq_of_eq _ ((f a).2.union hclop_s) hun,
        μ.add_disjoint (f a) ⟨⋃ i ∈ s, (f i).1, hclop_s⟩ hdisj_a,
        ih hdisj_s, Finset.sum_insert ha]

/-- Zero charge. -/
def zero : ClopenCharge X Γ where
  val := fun _ => 0
  empty := rfl
  add_disjoint := fun _ _ _ => (add_zero 0).symm

/-- Pointwise addition of charges. -/
def add (μ ν : ClopenCharge X Γ) : ClopenCharge X Γ where
  val := fun U => μ.val U + ν.val U
  empty := by simp [μ.empty, ν.empty]
  add_disjoint := fun U V h => by rw [μ.add_disjoint U V h, ν.add_disjoint U V h]; abel

/-- Pointwise negation of a charge. -/
def neg (μ : ClopenCharge X Γ) : ClopenCharge X Γ where
  val := fun U => -μ.val U
  empty := by simp [μ.empty]
  add_disjoint := fun U V h => by rw [μ.add_disjoint U V h, neg_add]

/-- Scalar multiplication of a charge by `R` (e.g. `ℚ`). -/
def smul {R : Type*} [Ring R] [Module R Γ] (c : R) (μ : ClopenCharge X Γ) : ClopenCharge X Γ where
  val := fun U => c • μ.val U
  empty := by rw [μ.empty, smul_zero]
  add_disjoint := fun U V h => by rw [μ.add_disjoint U V h, smul_add]

/-- Pushforward of a charge along a continuous map `f : X → Y`. -/
def pushforward (f : X → Y) (hf : Continuous f) (μ : ClopenCharge X Γ) : ClopenCharge Y Γ where
  val := fun U => μ.val ⟨f ⁻¹' U.1, U.2.preimage hf⟩
  empty := (μ.val_eq_of_eq _ isClopen_empty Set.preimage_empty).trans μ.empty
  add_disjoint := fun U V h =>
    (μ.val_eq_of_eq _ ((U.2.preimage hf).union (V.2.preimage hf)) Set.preimage_union).trans
      (μ.add_disjoint ⟨f ⁻¹' U.1, U.2.preimage hf⟩ ⟨f ⁻¹' V.1, V.2.preimage hf⟩ (h.preimage f))

/-- Dirac point-mass charge `w · δ_{x₀}`. -/
def dirac (x₀ : X) (w : Γ) : ClopenCharge X Γ where
  val := fun U => if x₀ ∈ U.1 then w else 0
  empty := by simp
  add_disjoint := fun U V h => by
    by_cases hU : x₀ ∈ U.1
    · have hV : x₀ ∉ V.1 := fun hv => Set.disjoint_left.mp h hU hv
      simp [hU, hV]
    · by_cases hV : x₀ ∈ V.1 <;> simp [hU, hV]

/-- Subtract point mass `w · δ_{x₀}` from `μ` (§7.1, Appendix B.1). -/
def subPointMass (μ : ClopenCharge X Γ) (x₀ : X) (w : Γ) : ClopenCharge X Γ :=
  μ.add (dirac x₀ (-w))

theorem subPointMass_apply (μ : ClopenCharge X Γ) (x₀ : X) (w : Γ)
    (U : {S : Set X // IsClopen S}) :
    (μ.subPointMass x₀ w).val U = if x₀ ∈ U.1 then μ.val U - w else μ.val U := by
  simp only [subPointMass, add, dirac]
  split_ifs <;> abel

/-- Restrict a charge on `X` to a clopen subspace `A ⊆ X`. -/
def restrict (μ : ClopenCharge X Γ) (A : Set X) (hA : IsClopen A) : ClopenCharge A Γ where
  val := fun U => μ.val ⟨Subtype.val '' U.1,
    ⟨hA.isClosed.isClosedMap_subtypeVal _ U.2.isClosed,
     hA.isOpen.isOpenMap_subtypeVal _ U.2.isOpen⟩⟩
  empty := (μ.val_eq_of_eq _ isClopen_empty (Set.image_empty Subtype.val)).trans μ.empty
  add_disjoint := fun U V h => by
    have hun : (Subtype.val '' (U.1 ∪ V.1) : Set X) = (Subtype.val '' U.1) ∪ (Subtype.val '' V.1) :=
      Set.image_union _ _ _
    have hdisj : Disjoint (Subtype.val '' U.1) (Subtype.val '' V.1) :=
      Set.disjoint_image_of_injective Subtype.val_injective h
    have hU' : IsClopen (Subtype.val '' U.1) :=
      ⟨hA.isClosed.isClosedMap_subtypeVal _ U.2.isClosed,
       hA.isOpen.isOpenMap_subtypeVal _ U.2.isOpen⟩
    have hV' : IsClopen (Subtype.val '' V.1) :=
      ⟨hA.isClosed.isClosedMap_subtypeVal _ V.2.isClosed,
       hA.isOpen.isOpenMap_subtypeVal _ V.2.isOpen⟩
    exact (μ.val_eq_of_eq _ (hU'.union hV') hun).trans (μ.add_disjoint ⟨_, hU'⟩ ⟨_, hV'⟩ hdisj)

theorem restrict_total (μ : ClopenCharge X Γ) (A : Set X) (hA : IsClopen A) :
    (μ.restrict A hA).total = μ.val ⟨A, hA⟩ :=
  μ.val_congr (by simp)

/-- Disjoint-union sum charge on `X ⊕ Y`. -/
def sum (μ : ClopenCharge X Γ) (ν : ClopenCharge Y Γ) : ClopenCharge (X ⊕ Y) Γ where
  val := fun U =>
    μ.val ⟨Sum.inl ⁻¹' U.1, U.2.preimage continuous_inl⟩ +
    ν.val ⟨Sum.inr ⁻¹' U.1, U.2.preimage continuous_inr⟩
  empty := by
    rw [μ.val_eq_of_eq _ isClopen_empty Set.preimage_empty,
        ν.val_eq_of_eq _ isClopen_empty Set.preimage_empty,
        μ.empty, ν.empty, add_zero]
  add_disjoint := fun U V h => by
    have hU1 := U.2.preimage continuous_inl
    have hV1 := V.2.preimage continuous_inl
    have hU2 := U.2.preimage continuous_inr
    have hV2 := V.2.preimage continuous_inr
    have h1 := μ.add_disjoint ⟨Sum.inl ⁻¹' U.1, hU1⟩ ⟨Sum.inl ⁻¹' V.1, hV1⟩ (h.preimage Sum.inl)
    have h2 := ν.add_disjoint ⟨Sum.inr ⁻¹' U.1, hU2⟩ ⟨Sum.inr ⁻¹' V.1, hV2⟩ (h.preimage Sum.inr)
    rw [μ.val_eq_of_eq _ (hU1.union hV1) Set.preimage_union,
        ν.val_eq_of_eq _ (hU2.union hV2) Set.preimage_union, h1, h2]
    abel

theorem sum_total (μ : ClopenCharge X Γ) (ν : ClopenCharge Y Γ) :
    (μ.sum ν).total = μ.total + ν.total := rfl

/-- A charge `μ` is **filling** if every nonempty clopen set `U` contains a nonempty proper
clopen subset `V ⊂ U` of any prescribed charge `w ∈ Γ` (§6, Appendix B.1). -/
def Filling (μ : ClopenCharge X Γ) : Prop :=
  ∀ (U : {S : Set X // IsClopen S}), U.1.Nonempty → ∀ w : Γ,
    ∃ V : {S : Set X // IsClopen S}, V.1.Nonempty ∧ V.1 ⊂ U.1 ∧ μ.val V = w

/-- Subtracting a point mass `w · δ_{x₀}` preserves filling unconditionally (Appendix B.1, §7.1):
split any nonempty clopen `U` into a nonempty proper clopen subset `W₀` and `U \ W₀`, pick the
half avoiding `x₀`, and apply filling inside it. -/
theorem Filling.subPointMass {μ : ClopenCharge X Γ} (hF : μ.Filling)
    (x₀ : X) (w₀ : Γ) :
    (μ.subPointMass x₀ w₀).Filling := by
  intro U hUne w
  obtain ⟨W₀, hW₀ne, hW₀sub, _⟩ := hF U hUne 0
  have hW_ex : ∃ W : {S : Set X // IsClopen S}, W.1.Nonempty ∧ W.1 ⊆ U.1 ∧ x₀ ∉ W.1 := by
    by_cases hx : x₀ ∈ W₀.1
    · refine ⟨⟨U.1 \ W₀.1, U.2.diff W₀.2⟩, ?_, Set.sdiff_subset, fun h => h.2 hx⟩
      obtain ⟨y, hyU, hyW⟩ := Set.exists_of_ssubset hW₀sub
      exact ⟨y, hyU, hyW⟩
    · exact ⟨W₀, hW₀ne, hW₀sub.1, hx⟩
  obtain ⟨W, hWne, hWU, hxW⟩ := hW_ex
  obtain ⟨V, hVne, hVW, hVw⟩ := hF W hWne w
  have hxV : x₀ ∉ V.1 := fun h => hxW (hVW.1 h)
  refine ⟨V, hVne, hVW.trans_subset hWU, ?_⟩
  simp [subPointMass_apply, hxV, hVw]

/-- On any Cantor space, every nonempty clopen `U` contains a nonempty clopen subset `W ⊆ U`
avoiding any given point `x₀`. -/
theorem exists_clopen_subset_notMem_of_isCantor (hC : IsCantor X)
    {U : Set X} (hU : IsClopen U) (hUne : U.Nonempty) (x₀ : X) :
    ∃ W : {S : Set X // IsClopen S}, W.1.Nonempty ∧ W.1 ⊆ U ∧ x₀ ∉ W.1 := by
  have : TopologicalSpace.MetrizableSpace X := hC.metrizable
  have : T2Space X := inferInstance
  obtain ⟨y, hyU, hyne⟩ : ∃ y ∈ U, y ≠ x₀ := by
    by_contra hno
    push Not at hno
    obtain ⟨z, hz⟩ := hUne
    have hUeq : U = {z} := Set.Subset.antisymm
      (fun a ha => by rw [hno a ha, ← hno z hz]; rfl)
      (Set.singleton_subset_iff.mpr hz)
    exact hC.noIsolated z (hUeq ▸ hU.isOpen)
  have hopen : IsOpen (U \ {x₀}) := hU.isOpen.sdiff isClosed_singleton
  have hymem : y ∈ U \ {x₀} := ⟨hyU, hyne⟩
  obtain ⟨W, hWclop, hyW, hWsub⟩ :=
    hC.clopenBasis.exists_subset_of_mem_open hymem hopen
  exact ⟨⟨W, hWclop⟩, ⟨y, hyW⟩, hWsub.trans Set.sdiff_subset, fun hx => (hWsub hx).2 rfl⟩

/-- Restricting a filling charge to a clopen set `A` remains filling. -/
theorem Filling.restrict {μ : ClopenCharge X Γ} (hF : μ.Filling)
    (A : Set X) (hA : IsClopen A) : (μ.restrict A hA).Filling := by
  intro U hUne w
  let U' : {S : Set X // IsClopen S} :=
    ⟨Subtype.val '' U.1,
      ⟨hA.isClosed.isClosedMap_subtypeVal _ U.2.isClosed,
       hA.isOpen.isOpenMap_subtypeVal _ U.2.isOpen⟩⟩
  obtain ⟨V', hV'ne, hV'U', hV'w⟩ := hF U' (hUne.image _) w
  let V : {S : Set A // IsClopen S} :=
    ⟨Subtype.val ⁻¹' V'.1, V'.2.preimage continuous_subtypeVal⟩
  have himg : Subtype.val '' V.1 = V'.1 := by
    ext x
    simp only [V, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨(hV'U'.1 hx).elim fun a ⟨_, ha⟩ => ha ▸ a.2, hx⟩⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hV'ne
    have hxA : x ∈ A := (hV'U'.1 hx).elim fun a ⟨_, ha⟩ => ha ▸ a.2
    exact ⟨⟨x, hxA⟩, hx⟩
  · constructor
    · intro a ha
      obtain ⟨b, hbU, hba⟩ := hV'U'.1 ha
      exact Subtype.ext hba ▸ hbU
    · intro hUV
      apply hV'U'.2
      intro x hx
      obtain ⟨a, haU, rfl⟩ := hx
      exact hUV haU
  · exact (μ.val_eq_of_eq _ V'.2 himg).trans hV'w

/-- Disjoint union of two filling charges is filling (§7.1). -/
theorem Filling.sum {μ : ClopenCharge X Γ} {ν : ClopenCharge Y Γ}
    (hμ : μ.Filling) (hν : ν.Filling) : (μ.sum ν).Filling := by
  intro U hUne w
  obtain ⟨z, hzU⟩ := hUne
  cases z with
  | inl x =>
    let Ux : {S : Set X // IsClopen S} := ⟨Sum.inl ⁻¹' U.1, U.2.preimage continuous_inl⟩
    obtain ⟨Vx, hVxne, hVxU, hVxw⟩ := hμ Ux ⟨x, hzU⟩ w
    have hpreL : Sum.inl ⁻¹' (Sum.inl '' Vx.1 : Set (X ⊕ Y)) = Vx.1 :=
      Set.preimage_image_eq _ Sum.inl_injective
    have hpreR : Sum.inr ⁻¹' (Sum.inl '' Vx.1 : Set (X ⊕ Y)) = ∅ := by ext y; simp
    have hVclop : IsClopen (Sum.inl '' Vx.1 : Set (X ⊕ Y)) :=
      ⟨isClosed_sum_iff.mpr ⟨by rw [hpreL]; exact Vx.2.isClosed, by rw [hpreR]; exact isClosed_empty⟩,
       isOpen_sum_iff.mpr ⟨by rw [hpreL]; exact Vx.2.isOpen, by rw [hpreR]; exact isOpen_empty⟩⟩
    let V : {S : Set (X ⊕ Y) // IsClopen S} := ⟨Sum.inl '' Vx.1, hVclop⟩
    refine ⟨V, hVxne.image _, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; exact hVxU.1 ha
    · intro hUV
      apply hVxU.2
      intro a ha
      have : Sum.inl a ∈ V.1 := hUV ha
      simpa [V] using this
    · change μ.val ⟨Sum.inl ⁻¹' V.1, _⟩ + ν.val ⟨Sum.inr ⁻¹' V.1, _⟩ = w
      rw [μ.val_eq_of_eq _ Vx.2 hpreL, ν.val_eq_of_eq _ isClopen_empty hpreR,
          ν.empty, add_zero, hVxw]
  | inr y =>
    let Uy : {S : Set Y // IsClopen S} := ⟨Sum.inr ⁻¹' U.1, U.2.preimage continuous_inr⟩
    obtain ⟨Vy, hVyne, hVyU, hVyw⟩ := hν Uy ⟨y, hzU⟩ w
    have hpreL : Sum.inl ⁻¹' (Sum.inr '' Vy.1 : Set (X ⊕ Y)) = ∅ := by ext x; simp
    have hpreR : Sum.inr ⁻¹' (Sum.inr '' Vy.1 : Set (X ⊕ Y)) = Vy.1 :=
      Set.preimage_image_eq _ Sum.inr_injective
    have hVclop : IsClopen (Sum.inr '' Vy.1 : Set (X ⊕ Y)) :=
      ⟨isClosed_sum_iff.mpr ⟨by rw [hpreL]; exact isClosed_empty, by rw [hpreR]; exact Vy.2.isClosed⟩,
       isOpen_sum_iff.mpr ⟨by rw [hpreL]; exact isOpen_empty, by rw [hpreR]; exact Vy.2.isOpen⟩⟩
    let V : {S : Set (X ⊕ Y) // IsClopen S} := ⟨Sum.inr '' Vy.1, hVclop⟩
    refine ⟨V, hVyne.image _, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩; exact hVyU.1 hb
    · intro hUV
      apply hVyU.2
      intro b hb
      have : Sum.inr b ∈ V.1 := hUV hb
      simpa [V] using this
    · change μ.val ⟨Sum.inl ⁻¹' V.1, _⟩ + ν.val ⟨Sum.inr ⁻¹' V.1, _⟩ = w
      rw [μ.val_eq_of_eq _ isClopen_empty hpreL, μ.empty, zero_add,
          ν.val_eq_of_eq _ Vy.2 hpreR, hVyw]

/-- Charge preservation by a homeomorphism `f : X ≃ₜ Y`. -/
def Preserves (μ : ClopenCharge X Γ) (ν : ClopenCharge Y Γ) (f : X ≃ₜ Y) : Prop :=
  ∀ U : {S : Set X // IsClopen S},
    ν.val ⟨f '' U.1, ⟨f.isClosedMap _ U.2.isClosed, f.isOpenMap _ U.2.isOpen⟩⟩ = μ.val U

/-- Color-graph invariance of a clopen charge: every color involution preserves the charge of
every clopen subset of its active domain (§6). -/
def Invariant {I : Type*} (G : ColorGraph X I) (μ : ClopenCharge X Γ) : Prop :=
  ∀ (i : I) (U : {S : Set X // IsClopen S}), U.1 ⊆ G.active i →
    μ.val ⟨G.turn i '' U.1,
      ⟨(G.turn i).isClosedMap _ U.2.isClosed, (G.turn i).isOpenMap _ U.2.isOpen⟩⟩ = μ.val U

end ClopenCharge


end Paper3
