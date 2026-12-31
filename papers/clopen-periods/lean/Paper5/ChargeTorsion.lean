import Paper5.ChargeFree

/-!
# Torsion and charges (Proposition 5)

A free action of a finite subgroup has a clopen fundamental domain. Applying
the charge to its translates forces the subgroup order to be a unit.
-/

namespace Paper5
open TopologicalSpace Subgroup

variable {Γ X R : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CommRing R]

namespace Transversal

def Separated (H : Subgroup Γ) (T : Set X) :=
  ∀ (g : H) (x : X), x ∈ T → (g : Γ) • x ∈ T → g = 1

def Sat (H : Subgroup Γ) (T : Set X) : Set X := {x | ∃ g : H, (g : Γ) • x ∈ T}

theorem sat_clopen (H : Subgroup Γ) [Finite H] {T : Set X} (hT : IsClopen T) :
    IsClopen (Sat H T) := by
  have he : Sat H T = ⋃ g : H, ((g : Γ) • ·) ⁻¹' T := by
    ext x
    simp [Sat]
  rw [he]
  exact isClopen_iUnion_of_finite fun _ => hT.preimage (continuous_const_smul _)

omit [TopologicalSpace X] [ContinuousConstSMul Γ X] in
theorem mono {T U : Set X} {H : Subgroup Γ} (h : T ⊆ U) : Sat H T ⊆ Sat H U :=
  fun _ ⟨g, hg⟩ => ⟨g, h hg⟩

omit [TopologicalSpace X] [ContinuousConstSMul Γ X] in
theorem enlarge {H : Subgroup Γ} {T U : Set X} (ht : Separated H T) (hu : Separated H U) :
    Separated H (T ∪ (U \ Sat H T)) := by
  rintro g x (hx | hx) (hg | hg)
  · exact ht g x hx hg
  · exact (hg.2 ⟨g⁻¹, by simpa using hx⟩).elim
  · exact (hx.2 ⟨g, hg⟩).elim
  · exact hu g x hx.1 hg.1

theorem small [TotallySeparatedSpace X] (H : Subgroup Γ) [Finite H]
    (hf : ∀ (g : H) (x : X), (g : Γ) • x = x → g = 1) (x : X) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Separated H U := by
  have loc (g : H) : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, (g : Γ) • y ∈ U → g = 1 := by
    by_cases hg : g = 1
    · exact ⟨Set.univ, isClopen_univ, trivial, fun _ _ _ => hg⟩
    obtain ⟨V, hv, hx, hnx⟩ := exists_isClopen_of_totally_separated
      (show x ≠ (g : Γ) • x from fun h => hg (hf g x h.symm))
    exact ⟨V ∩ ((g : Γ) • ·) ⁻¹' Vᶜ,
      hv.inter (hv.compl.preimage (continuous_const_smul _)), ⟨hx, hnx⟩,
      fun _ hy hgy => (hy.2 hgy.1).elim⟩
  choose U hu hx hsep using loc
  exact ⟨⋂ g, U g, isClopen_iInter_of_finite hu, Set.mem_iInter.mpr hx,
    fun g y hy hgy => hsep g y (Set.mem_iInter.mp hy g) (Set.mem_iInter.mp hgy g)⟩

theorem exists_unique [TotallySeparatedSpace X] [CompactSpace X] (H : Subgroup Γ) [Finite H]
    (hf : ∀ (g : H) (x : X), (g : Γ) • x = x → g = 1) :
    ∃ T : Set X, IsClopen T ∧ ∀ x : X, ∃! g : H, (g : Γ) • x ∈ T := by
  classical
  choose U hu hx hsep using small H hf
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U
    (fun x _ => (hu x).isOpen.mem_nhds (hx x))
  have partial_cover (t : Finset X) : ∃ T : Set X, IsClopen T ∧ Separated H T ∧
      ∀ x ∈ t, U x ⊆ Sat H T := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, isClopen_empty, fun _ _ h => h.elim, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨T, hT, ht, hc⟩ := ih
      refine ⟨T ∪ (U a \ Sat H T), hT.union ((hu a).diff (sat_clopen H hT)),
        enlarge ht (hsep a), ?_⟩
      intro x h y hy
      rcases Finset.mem_insert.mp h with rfl | h
      · by_cases hh : y ∈ Sat H T
        · exact mono Set.subset_union_left hh
        · exact ⟨1, by simpa using (show y ∈ T ∪ (U x \ Sat H T) from Or.inr ⟨hy, hh⟩)⟩
      · exact mono Set.subset_union_left (hc x h hy)
  obtain ⟨T, hT, ht, hc⟩ := partial_cover s
  refine ⟨T, hT, fun x => ?_⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨g, hg⟩ := hc z hz hxz
  refine ⟨g, hg, fun k hk => ?_⟩
  exact mul_inv_eq_one.mp (ht (k * g⁻¹) _ hg (by simpa [mul_smul] using hk))

end Transversal

theorem Charge.finite_subgroup_isUnit [TotallySeparatedSpace X] [CompactSpace X]
    (μ : Charge Γ X R) (H : Subgroup Γ) [Finite H]
    (hf : ∀ (g : H) (x : X), (g : Γ) • x = x → g = 1) : IsUnit (Nat.card H : R) := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨T, hT, hu⟩ := Transversal.exists_unique H hf
  let f := charFn (⟨T, hT⟩ : Clopens X)
  have hsum : (∑ g : H, pull (g : Γ) f) = 1 := by
    ext x
    obtain ⟨a, ha, h⟩ := hu x
    rw [sum_apply, Finset.sum_eq_single a]
    · rw [pull_apply, charFn_apply, ite_eq_left (show (a : Γ) • x ∈ (⟨T, hT⟩ : Clopens X) from ha)]
      rfl
    · intro g _ hg
      rw [pull_apply, charFn_apply, ite_eq_right
        (show (g : Γ) • x ∉ (⟨T, hT⟩ : Clopens X) from fun hh => hg (h g hh))]
    · simp
  have h := congrArg μ.val hsum
  simp_rw [map_sum, μ.inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ.unit] at h
  rw [Nat.card_eq_fintype_card]
  exact isUnit_of_mul_isUnit_left (y := μ.val f) (by rw [h]; exact isUnit_one)

theorem Charge.ordersInvertible [TotallySeparatedSpace X] [CompactSpace X]
    (μ : Charge Γ X R) (hf : ∀ (g : Γ) (x : X), g • x = x → g = 1) :
    OrdersInvertible Γ R := by
  intro g hg
  let := hg.finite_zpowers
  rw [← Nat.card_zpowers]
  exact μ.finite_subgroup_isUnit _ fun a x ha => Subtype.ext (hf a x ha)

/-- Proposition 5. The countability and infinitude assumptions enter only in Lemma 4. -/
theorem proposition5 [Countable Γ] [Infinite Γ] :
    HasFreeCharge Γ R ↔ OrdersInvertible Γ R := by
  refine ⟨?_, lemma4⟩
  rintro ⟨X, t, hc, act, cont, hf, ⟨μ⟩⟩
  exact μ.ordersInvertible hf

end Paper5

