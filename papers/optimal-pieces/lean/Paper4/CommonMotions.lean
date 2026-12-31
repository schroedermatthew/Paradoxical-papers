import Paper4.Proposition15
import Paper4.ClopenHall

/-!
# Paper 4: three pieces for each copy with only `m + 2` different motions (Theorem 17 (c))
-/

namespace Paper4

open MulAction Topology

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] {m : ℕ}

/-- The motions for copy `j` are `a`, `b` and `d j`. -/
def commonMotions (d : Fin 2 ⊕ Fin m → Γ) (p : Fin m × Fin 3) : Γ :=
  ![d (Sum.inl 0), d (Sum.inl 1), d (Sum.inr p.1)] p.2

/-- Free generators are different. -/
theorem IsFreeCyclic.injective {ι : Type*} {d : ι → Γ} (h : IsFreeCyclic d X) : Function.Injective d := fun i i' e =>
  FreeGroup.of_injective (h.free (by rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, e]))

theorem range_commonMotions (hm : 1 ≤ m) (d : Fin 2 ⊕ Fin m → Γ) : Set.range (commonMotions d) = Set.range d := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨j, i⟩, rfl⟩
    fin_cases i
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inl 1, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩
  · rintro _ ⟨i | j, rfl⟩
    · fin_cases i
      · exact ⟨(⟨0, hm⟩, 0), rfl⟩
      · exact ⟨(⟨0, hm⟩, 1), rfl⟩
    · exact ⟨(j, 2), rfl⟩

/-- These are `m + 2` motions, if `a`, `b` and the `d j` are different. -/
theorem ncard_range_commonMotions (hm : 1 ≤ m) {d : Fin 2 ⊕ Fin m → Γ} (hd : Function.Injective d) :
    (Set.range (commonMotions d)).ncard = m + 2 := by
  rw [range_commonMotions hm, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hd, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, add_comm]

/-- **The expansion of the graph with `m + 2` motions.** -/
theorem expands_common (hm : 2 ≤ m) {d : Fin 2 ⊕ Fin m → Γ} (h : IsFreeCyclic d X) :
    Expands (Set.univ : Set X) (fun _ : Fin m => Set.univ) Prod.fst (commonMotions d) (1 + 1 / (m : ℝ)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro E Y _ hY
    -- already the motion `a` leads to `m |E|` targets
    have h1 : ((Finset.univ : Finset (Fin m)) ×ˢ E).card ≤ Y.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, d (Sum.inl 0) • p.2)) ?_ ?_
      · rintro ⟨j, x⟩ hx
        exact hY x (Finset.mem_product.1 hx).2 (j, 0) (Set.mem_univ _)
      · rintro ⟨j, x⟩ _ ⟨j', x'⟩ _ hxx'
        have h2 := Prod.mk.inj hxx'
        exact Prod.ext h2.1 (smul_left_cancel _ h2.2)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (m : ℝ) * E.card ≤ Y.card := by exact_mod_cast h1
    have h3 : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm0]
      linarith
    have h4 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    nlinarith
  · intro F N _ hN
    let E : Finset X := F.image Prod.snd
    let K₀ : Finset (X × (Fin 2 ⊕ Fin m)) := (Finset.univ ×ˢ E).image fun p : Fin 2 × X => ((d (Sum.inl p.1))⁻¹ • p.2, Sum.inl p.1)
    let K₁ : Finset (X × (Fin 2 ⊕ Fin m)) := F.image fun q => ((d (Sum.inr q.1))⁻¹ • q.2, Sum.inr q.1)
    have hK₀ : K₀.card = 2 * E.card := by
      rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rintro ⟨i, x⟩ ⟨i', x'⟩ hxx'
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx'
      obtain rfl := Sum.inl_injective h2
      exact Prod.ext rfl (smul_left_cancel _ h1)
    have hK₁ : K₁.card = F.card := by
      refine Finset.card_image_of_injective _ ?_
      rintro ⟨i, x⟩ ⟨i', x'⟩ hxx'
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx'
      obtain rfl := Sum.inr_injective h2
      exact Prod.ext rfl (smul_left_cancel _ h1)
    have hdisj : Disjoint K₀ K₁ := by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 he'
      exact Sum.inr_ne_inl (congrArg Prod.snd hq)
    have hedges : (K₀ ∪ K₁).card ≤ (N ∪ E).card := by
      refine card_edges_le_of_motions h.comap fun e he => ?_
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨⟨i, y⟩, hp, rfl⟩ := Finset.mem_image.1 he
        have hy : y ∈ E := (Finset.mem_product.1 hp).2
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        refine ⟨Finset.mem_union_left _ ?_, ?_⟩
        · fin_cases i
          · exact hN q hq (q.1, 0) rfl (Set.mem_univ _)
          · exact hN q hq (q.1, 1) rfl (Set.mem_univ _)
        · rw [smul_inv_smul]
          exact Finset.mem_union_right _ hy
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
        refine ⟨Finset.mem_union_left _ (hN q hq (q.1, 2) rfl (Set.mem_univ _)), ?_⟩
        rw [smul_inv_smul]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
    rw [Finset.card_union_of_disjoint hdisj, hK₀, hK₁] at hedges
    have h1 : F.card + E.card ≤ N.card := by
      have := Finset.card_union_le N E
      omega
    have h2 : F.card ≤ m * E.card := by
      have h3 : F ⊆ (Finset.univ : Finset (Fin m)) ×ˢ E := fun q hq =>
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩
      simpa [Finset.card_product] using Finset.card_le_card h3
    have h1' : (F.card : ℝ) + E.card ≤ N.card := by exact_mod_cast h1
    have h2' : (F.card : ℝ) ≤ m * E.card := by exact_mod_cast h2
    have h3 : (F.card : ℝ) / m ≤ E.card := by
      rw [div_le_iff₀ hm0]
      linarith
    calc (1 + 1 / (m : ℝ)) * F.card = F.card + F.card / m := by ring
      _ ≤ N.card := by linarith

/-- **Proposition 15 with only `m + 2` different motions.** -/
theorem proposition15_common [TopologicalSpace X] [ContinuousConstSMul Γ X] [T2Space X] [RegularSpace X] [Countable X]
    (hm : 2 ≤ m) {d : Fin 2 ⊕ Fin m → Γ} (h : IsFreeCyclic d X) :
    ∃ P : Fin m × Fin 3 → Set X, IsSolution Set.univ Prod.fst (commonMotions d) P ∧ ∀ i, IsClopen (P i) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨P, hP, hP'⟩ := clopenHall isClopen_univ (fun _ => isClopen_univ) (by positivity) (expands_common hm h)
  exact ⟨P, hP.isSolution, hP'⟩

/-- The same without a topology and without the restriction to countable spaces. -/
theorem solution_common (hm : 2 ≤ m) {d : Fin 2 ⊕ Fin m → Γ} (h : IsFreeCyclic d X) :
    ∃ P : Fin m × Fin 3 → Set X, IsSolution Set.univ Prod.fst (commonMotions d) P := by
  have h1 := expands_common hm h
  have h2 : Expands (Set.univ : Set X) (fun _ : Fin m => Set.univ) Prod.fst (commonMotions d) 1 := by
    have h3 : (1 : ℝ) ≤ 1 + 1 / m := by
      have : (0 : ℝ) ≤ 1 / m := by positivity
      linarith
    exact ⟨fun E Y hE hY => (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans (h1.source E Y hE hY),
      fun F N hF hN => (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans (h1.target F N hF hN)⟩
  obtain ⟨P, hP⟩ := ordinaryHall h2
  exact ⟨P, hP.isSolution⟩

end Paper4
