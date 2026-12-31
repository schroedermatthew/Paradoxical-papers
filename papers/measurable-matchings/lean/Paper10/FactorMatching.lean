import Paper10.Bernoulli

/-!
# Paper 10: Cayley graphs of groups that are not amenable (Section 9)

Let `Γ` be a finitely generated group that is not amenable, with a finite symmetric set `S` of generators that does not contain the identity. The
graph of `S` on the free part of `[0, 1] ^ Γ` has a Borel matching that covers almost every vertex (`cayley_matching`). In other words, the Cayley
graph of `Γ` has a perfect matching that is a factor of independent random variables (`factor_matching`). This is the theorem of Csóka and Lippner,
and for bipartite Cayley graphs that of Lyons and Nazarov.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal unitInterval

variable {Γ : Type*} [Group Γ] {S : Finset Γ}

/-- A group with a finite set of generators is countable. -/
theorem countable_of_generating (hS : IsGenerating S) : Countable Γ := by
  -- every element is a product of a list of generators
  refine Surjective.countable (f := fun l : List S => (l.map Subtype.val).prod) fun g => ?_
  have hg : g ∈ Subgroup.closure (S : Set Γ) := hS.closure ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact ⟨[⟨s, hs⟩], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨l, rfl⟩ := iha
    obtain ⟨l', rfl⟩ := ihb
    exact ⟨l ++ l', by simp⟩
  | inv a _ iha =>
    obtain ⟨l, rfl⟩ := iha
    refine ⟨(List.map (fun y : S => (⟨(y : Γ)⁻¹, hS.inv_mem y y.2⟩ : S)) l).reverse, ?_⟩
    change (List.map Subtype.val (List.map (fun y : S => (⟨(y : Γ)⁻¹, hS.inv_mem y y.2⟩ : S)) l).reverse).prod = (List.map Subtype.val l).prod⁻¹
    rw [List.map_reverse, List.map_map, List.prod_inv_reverse, List.map_map]
    rfl

open scoped Pointwise in
/-- A finite group is amenable. -/
theorem infinite_of_not_amenable (hΓ : ¬Amenable Γ) : Infinite Γ := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  refine hΓ ⟨fun s => (s.ncard : ℝ≥0∞) / Nat.card Γ, ?_, fun s t hst => ?_, fun g s => ?_⟩
  · change ((univ : Set Γ).ncard : ℝ≥0∞) / Nat.card Γ = 1
    rw [ncard_univ, ENNReal.div_self (by exact_mod_cast Nat.card_pos.ne') (ENNReal.natCast_ne_top _)]
  · change ((s ∪ t).ncard : ℝ≥0∞) / Nat.card Γ = s.ncard / Nat.card Γ + t.ncard / Nat.card Γ
    rw [ncard_union_eq hst (toFinite _) (toFinite _), Nat.cast_add, ENNReal.add_div]
  · change ((g • s).ncard : ℝ≥0∞) / Nat.card Γ = s.ncard / Nat.card Γ
    rw [ncard_smul_set]

/-- **Cayley graphs of nonamenable groups.** Let `S` be a finite symmetric set of generators of a group `Γ` that is not amenable, and suppose
that `S` does not contain the identity. Then a Borel matching of the graph of `S` on the free part of `[0, 1] ^ Γ` covers almost every vertex. -/
theorem cayley_matching (hS : IsGenerating S) (hΓ : ¬Amenable Γ) :
    ∃ m : FreePart Γ → FreePart Γ, IsMatching (actionGraph S (FreePart Γ)) m ∧ Measurable m ∧ ∀ᵐ x ∂freeMeasure Γ, m x ≠ x := by
  have := countable_of_generating hS
  have := infinite_of_not_amenable hΓ
  obtain ⟨c₀, h0, h1⟩ := bernoulli_gap hS hΓ
  exact action_matching hS freeAction_freePoints (measurable_smul_free measurable_translate)
    (measurePreserving_smul_free measurable_translate measurePreserving_translate product_free) h0 h1

/-- **A perfect matching of the Cayley graph as a factor of independent random variables.** There is a map `F` that assigns to every configuration
`x` in `[0, 1] ^ Γ` a partner map `F x` on `Γ`. It is measurable, commutes with the action of `Γ`, and for almost every `x` it is a perfect
matching of the Cayley graph. -/
theorem factor_matching (hS : IsGenerating S) (hΓ : ¬Amenable Γ) :
    ∃ F : (Γ → I) → Γ → Γ, (∀ a b, MeasurableSet {x | F x a = b}) ∧ (∀ g x a, F (translate g x) a = g * F x (g⁻¹ * a)) ∧
      ∀ᵐ x ∂product Γ, IsMatching (SimpleGraph.mulCayley (S : Set Γ)) (F x) ∧ ∀ a, F x a ≠ a := by
  classical
  have := countable_of_generating hS
  have hfree := freeAction_freePoints (Γ := Γ) (Y := Γ → I)
  have hmeas : ∀ g : Γ, Measurable fun x : FreePart Γ => g • x := measurable_smul_free measurable_translate
  have hset : MeasurableSet (freePoints Γ (Γ → I)) := measurableSet_freePoints measurable_translate
  obtain ⟨m, hm, hmm, hcov⟩ := cayley_matching hS hΓ
  -- partners lie in the same orbit
  have h1 : ∀ (x : FreePart Γ) (a : Γ), ∃ b : Γ, m (a⁻¹ • x) = b⁻¹ • x := fun x a => by
    by_cases h : m (a⁻¹ • x) = a⁻¹ • x
    · exact ⟨a, h⟩
    · obtain ⟨s, -, h2⟩ := (actionGraph_adj hS hfree).1 (hm.adj _ h)
      exact ⟨a * s⁻¹, by rw [← h2, ← mul_smul, mul_inv_rev, inv_inv]⟩
  choose f hf using h1
  have huniq : ∀ (x : FreePart Γ) (a b : Γ), f x a = b ↔ m (a⁻¹ • x) = b⁻¹ • x := fun x a b =>
    ⟨fun h => h ▸ hf x a, fun h => inv_injective (hfree.inj ((hf x a).symm.trans h))⟩
  let F : (Γ → I) → Γ → Γ := fun x a => if hx : x ∈ freePoints Γ (Γ → I) then f ⟨x, hx⟩ a else a
  refine ⟨F, fun a b => ?_, fun g x a => ?_, ?_⟩
  · have h2 : {x | F x a = b} = Subtype.val '' {x : FreePart Γ | m (a⁻¹ • x) = b⁻¹ • x} ∪ ((freePoints Γ (Γ → I))ᶜ ∩ {_x | a = b}) := by
      ext x
      by_cases hx : x ∈ freePoints Γ (Γ → I)
      · simp only [F, mem_ofPred_eq, dite_eq_left hx, huniq]
        constructor
        · exact fun h => .inl ⟨⟨x, hx⟩, h, rfl⟩
        · rintro (⟨y, hy, rfl⟩ | h)
          · exact hy
          · exact absurd hx h.1
      · simp only [F, mem_ofPred_eq, dite_eq_right hx]
        exact ⟨fun h => .inr ⟨hx, h⟩, fun h => h.elim (fun ⟨y, _, hy⟩ => absurd (hy ▸ y.2) hx) fun h => h.2⟩
    rw [h2]
    refine (hset.subtype_image ?_).union (hset.compl.inter (MeasurableSet.const _))
    exact measurableSet_eq_fun (hmm.comp (hmeas _)) (hmeas _)
  · by_cases hx : x ∈ freePoints Γ (Γ → I)
    · have hx' : translate g x ∈ freePoints Γ (Γ → I) := smul_mem_freePoints hx g
      simp only [F, dite_eq_left hx, dite_eq_left hx']
      rw [huniq]
      have h2 := hf ⟨x, hx⟩ (g⁻¹ * a)
      have h3 : (⟨translate g x, hx'⟩ : FreePart Γ) = g • ⟨x, hx⟩ := rfl
      rw [h3, ← mul_smul, ← mul_smul, mul_inv_rev, inv_mul_cancel_right]
      rw [mul_inv_rev, inv_inv] at h2; exact h2
    · have hx' : translate g x ∉ freePoints Γ (Γ → I) := fun h => hx (by
        have h2 : g⁻¹ • translate g x ∈ freePoints Γ (Γ → I) := smul_mem_freePoints h g⁻¹
        have h3 : g⁻¹ • translate g x = x := by
          change translate g⁻¹ (translate g x) = x
          rw [← translate_mul, inv_mul_cancel, translate_one]
        rwa [h3] at h2)
      simp only [F, dite_eq_right hx, dite_eq_right hx', mul_inv_cancel_left]
  · -- almost every orbit is covered
    have h2 : ∀ᵐ x ∂freeMeasure Γ, ∀ a : Γ, m (a⁻¹ • x) ≠ a⁻¹ • x := ae_all_iff.2 fun a =>
      (measurePreserving_smul_free measurable_translate measurePreserving_translate product_free a⁻¹).quasiMeasurePreserving.ae hcov
    have h3 : ∀ᵐ x ∂product Γ, x ∈ freePoints Γ (Γ → I) := product_free
    have h4 : product Γ (Subtype.val '' {x : FreePart Γ | ¬∀ a : Γ, m (a⁻¹ • x) ≠ a⁻¹ • x}) = 0 := by
      have h5 : freeMeasure Γ {x : FreePart Γ | ¬∀ a : Γ, m (a⁻¹ • x) ≠ a⁻¹ • x} = 0 := h2
      rwa [freeMeasure, freeRestrict, (MeasurableEmbedding.subtypeVal hset).comap_apply] at h5
    filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h4] with x hx h5
    have h6 : ∀ a : Γ, m (a⁻¹ • ⟨x, hx⟩) ≠ a⁻¹ • ⟨x, hx⟩ := by
      by_contra h; exact h5 ⟨⟨x, hx⟩, h, rfl⟩
    have h7 : ∀ a, F x a = f ⟨x, hx⟩ a := fun a => by simp only [F, dite_eq_left hx]
    have h8 : ∀ a, F x a ≠ a := fun a h => h6 a ((huniq _ _ _).1 (h7 a ▸ h))
    refine ⟨⟨fun a => ?_, fun a _ => ?_⟩, h8⟩
    · rw [h7, h7, huniq, ← hf, hm.invol]
    · -- the partner is a neighbor
      obtain ⟨s, hs, h9⟩ := (actionGraph_adj hS hfree).1 (hm.adj _ (h6 a))
      rw [hf, ← mul_smul] at h9
      have h10 : f ⟨x, hx⟩ a = a * s⁻¹ := by rw [← inv_inj, ← hfree.inj h9]; group
      rw [SimpleGraph.mulCayley_adj']
      exact ⟨fun h => h8 a h.symm, s⁻¹, hS.inv_mem s hs, .inl (by rw [h7, h10])⟩

end Paper10
