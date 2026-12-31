import Paper2.Cells
import Paper2.Refinement

/-!
Dividing nonempty clopens into equal cells for §§4 and 10.3. In the
signed case nonemptiness is separate from the value of each cell.
-/

namespace Paper2.Cells
open TopologicalSpace Avoidance Pairing Filling

variable {X J Q : Type*} [TopologicalSpace X]
  [AddCommMonoid Q] {μ : Set X → Q}
  {a : J → Set X → ℚ} {D : Set X} {n : ℕ}

/-- The induction needs both parts of each proper binary split to be
nonempty, including the part left over for all subsequent cuts. -/
private theorem split_n (q : Q)
    (cut : ∀ A : Set X, IsClopen A → A.Nonempty → ∀ m : ℕ, 0 < m →
      q + m • q = μ A → ∃ U : Set X, IsClopen U ∧ (A ∩ U).Nonempty ∧
        (A \ U).Nonempty ∧ μ (A ∩ U) = q ∧ μ (A \ U) = m • q)
    (hd : IsClopen D) (hne : D.Nonempty) (hn : 0 < n) (hv : n • q = μ D) :
    ∃ P : Fin n → Set X, (∀ i, IsClopen (P i) ∧ (P i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = D ∧
      ∀ i j, μ (P i) = μ (P j) := by
  suffices ∃ P : Fin n → Set X, (∀ i, IsClopen (P i) ∧ (P i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = D ∧ ∀ i, μ (P i) = q by
    obtain ⟨P, hc, hp, hu, he⟩ := this
    exact ⟨P, hc, hp, hu, fun i j => (he i).trans (he j).symm⟩
  induction n generalizing D with
  | zero => omega
  | succ n ih =>
    by_cases hm : n = 0
    · subst n
      refine ⟨fun _ => D, fun _ => ⟨hd, hne⟩, ?_, ?_, fun _ => by simpa using hv.symm⟩
      · exact fun i j h => (h (Fin.ext (by omega))).elim
      · ext x
        exact Set.mem_iUnion.trans ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩
    have hp : 0 < n := Nat.pos_of_ne_zero hm
    rw [succ_nsmul, add_comm] at hv
    obtain ⟨U, hu, h₁, h₂, hv₁, hv₂⟩ := cut D hd hne n hp hv
    obtain ⟨P, hc, hdis, hcvr, he⟩ := ih (hd.diff hu) h₂ hp hv₂.symm
    have hsep (i : Fin n) : Disjoint (D ∩ U) (P i) := by
      have hs : P i ⊆ D \ U := hcvr ▸ Set.subset_iUnion P i
      exact Set.disjoint_left.mpr fun _ hx hy => (hs hy).2 hx.2
    refine ⟨Fin.cons (D ∩ U) P, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hd.inter hu, h₁⟩
      | succ i => simpa using hc i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · rename_i j
        exact fun _ => by simpa using hsep j
      · rename_i i
        exact fun _ => by simpa using (hsep i).symm
      · rename_i i j
        intro h
        simpa using @hdis i j (fun heq => h (congrArg Fin.succ heq))
    · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
      simp [Function.comp_def, hcvr]
    · intro i
      cases i using Fin.cases with
      | zero => exact hv₁
      | succ i => simpa using he i

/-- Splitting the empty set precludes a positive multiple of a nonzero
value from vanishing. No cancellation property is needed. -/
private theorem nsmul_ne_zero (h : Splitting μ) {q : Q} (hq : q ≠ 0) {m : ℕ}
    (hm : 0 < m) : m • q ≠ 0 := by
  cases m with
  | zero => omega
  | succ m =>
    intro he
    rw [succ_nsmul] at he
    obtain ⟨D, _, _, hd⟩ := h.split_value ∅ isClopen_empty _ _ (he.trans h.empty.symm)
    exact hq (by simpa [h.empty] using hd.symm)

/-- Equal pieces for the divisible positive cone, also when addition
in the cone is not cancellative. -/
theorem equalCells_splitting (h : Splitting μ) (hv : DivisibleCone Q) : EqualCells μ := by
  intro D hd hne n hn
  obtain ⟨q, hq⟩ := hv (μ D) n hn
  have hq₀ : q ≠ 0 := by
    rintro rfl
    exact h.detects D hd hne (by simpa using hq.symm)
  refine split_n q ?_ hd hne hn hq
  intro A ha _ m hm hsum
  obtain ⟨U, hu, he, hf⟩ := h.split_value A ha _ _ hsum
  refine ⟨U, hu, (h.nonempty_iff (ha.inter hu)).mpr ?_,
    (h.nonempty_iff (ha.diff hu)).mpr ?_, he, hf⟩
  · rwa [he]
  · rw [hf]
    exact nsmul_ne_zero h hq₀ hm

/-- The filling property gives a proper nonempty first cell, even when
the common value is zero. Properness keeps the remainder nonempty. -/
theorem equalCells_filling (h : ∀ j, ClopenCharge (a j)) (hf : Fills a) :
    EqualCells (vector a) := by
  intro D hd hne n hn
  let q : J → ℚ := fun j => a j D / n
  have hq : n • q = vector a D := by
    ext j
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  refine split_n q ?_ hd hne hn hq
  intro A ha hneA m _ hsum
  obtain ⟨U, hu, hneU, hs, he⟩ := hf A ha hneA q
  have hu' : A ∩ U = U := Set.inter_eq_self_of_subset_right hs.1
  refine ⟨U, hu, by rwa [hu'], Set.sdiff_nonempty.mpr hs.2, by rw [hu']; exact funext he, ?_⟩
  apply add_left_cancel (a := q)
  have hpart := partition (vector_value h) ha hu
  rw [hu', show vector a U = q from funext he] at hpart
  exact hpart.trans hsum.symm

theorem isClopen_val_image {A : Set X} (ha : IsClopen A) {D : Set A}
    (hd : IsClopen D) : IsClopen (Subtype.val '' D : Set X) :=
  ⟨ha.1.isClosedMap_subtypeVal _ hd.1, ha.2.isOpenMap_subtypeVal _ hd.2⟩

theorem clopenValue_value (hμ : ClopenValue μ) {A : Set X} (ha : IsClopen A) :
    ClopenValue (value μ A) := by
  constructor
  · simp [value, hμ.empty]
  · intro D E hd he hde
    rw [value, Set.image_union]
    exact hμ.union _ _ (isClopen_val_image ha hd) (isClopen_val_image ha he)
      (Set.disjoint_image_of_injective Subtype.val_injective hde)

omit [TopologicalSpace X] [AddCommMonoid Q] in
@[simp] theorem value_univ (μ : Set X → Q) (A : Set X) : value μ A Set.univ = μ A := by
  have he : (Subtype.val '' (Set.univ : Set A) : Set X) = A := by
    ext x
    simp
  exact congrArg μ he

/-- Restrict the splitting property to a clopen subspace. -/
theorem splitting_value (h : Splitting μ) {A : Set X} (ha : IsClopen A) :
    Splitting (value μ A) where
  toClopenValue := clopenValue_value h.toClopenValue ha
  detects D hd hne := h.detects _ (isClopen_val_image ha hd) (Set.image_nonempty.mpr hne)
  split_value := by
    intro D hd q r he
    obtain ⟨U, hu, hq, hr⟩ := h.split_value _ (isClopen_val_image ha hd) q r he
    refine ⟨Subtype.val ⁻¹' U, hu.preimage continuous_subtypeVal, ?_, ?_⟩
    · rwa [value, Set.image_inter_preimage]
    · rwa [value, Set.image_sdiff_preimage]

theorem charge_value {ρ : Set X → ℚ} (h : ClopenCharge ρ) {A : Set X}
    (ha : IsClopen A) : ClopenCharge (value ρ A) := by
  intro U V hu hv
  simp only [value, Set.image_inter Subtype.val_injective, Set.image_sdiff Subtype.val_injective]
  exact h _ _ (isClopen_val_image ha hu) (isClopen_val_image ha hv)

/-- Pull the proper subcell back into the subtype. Empty and zero-valued
sets still have different roles in this restriction. -/
theorem fills_value (hf : Fills a) {A : Set X} (ha : IsClopen A) :
    Fills (fun j => value (a j) A) := by
  intro D hd hne q
  obtain ⟨U, hu, hneU, hs, he⟩ := hf _ (isClopen_val_image ha hd)
    (Set.image_nonempty.mpr hne) q
  let V : Set A := Subtype.val ⁻¹' U
  have him : Subtype.val '' V = U := Set.image_preimage_eq_of_subset
    (fun x hx => by obtain ⟨z, _, hz⟩ := hs.1 hx; exact ⟨z, hz⟩)
  refine ⟨V, hu.preimage continuous_subtypeVal,
    (Set.image_nonempty (f := Subtype.val)).mp ?_, ⟨?_, ?_⟩, ?_⟩
  · rwa [him]
  · intro x hx
    obtain ⟨y, hy, heq⟩ := hs.1 hx
    exact Subtype.val_injective heq ▸ hy
  · intro hv
    exact hs.2 (him ▸ Set.image_mono hv)
  · intro i
    change a i (Subtype.val '' V) = q i
    rw [him]
    exact he i

section Homogeneity

variable [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]

theorem homogeneous_splitting (h : Splitting μ) : Homogeneous μ := by
  intro A B ha hb hna hnb he
  have : Nonempty A := hna.to_subtype
  have : Nonempty B := hnb.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp ha.1.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp hb.1.isCompact
  exact splitting_homeomorph (splitting_value h ha) (splitting_value h hb)
    (by rwa [value_univ, value_univ])

theorem homogeneous_filling (h : ∀ j, ClopenCharge (a j)) (hf : Fills a) :
    Homogeneous (vector a) := by
  intro A B ha hb hna hnb he
  have : Nonempty A := hna.to_subtype
  have : Nonempty B := hnb.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp ha.1.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp hb.1.isCompact
  obtain ⟨f, hpres⟩ := filling_homeomorph (fun j => charge_value (h j) ha)
    (fun j => charge_value (h j) hb) (fills_value hf ha) (fills_value hf hb)
    (fun j => by rw [value_univ, value_univ]; exact congrFun he j)
  exact ⟨f, fun U hu => funext (hpres U hu)⟩

end Homogeneity

end Paper2.Cells
