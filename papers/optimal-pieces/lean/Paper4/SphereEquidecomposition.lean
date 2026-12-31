import Paper4.SphereGaps
import Paper4.Equidecomposition

/-!
# Paper 4: clopen subsets of a rational sphere are equidecomposable (end of Section 12.4)
-/

namespace Paper4

open Metric Topology Set MulAction

variable {n : ℕ} {q : ℝ}

/-- Finitely many rational rotations take every rational point of the sphere into a given nonempty relatively open set. -/
theorem exists_rotation_cover (hn : 2 ≤ n) {Q : Set (ratSphereSpace n q)} (hQ : IsOpen Q) (hne : Q.Nonempty) :
    ∃ (M : ℕ) (g : Fin M → ratRotations n), ∀ x : ratSphereSpace n q, ∃ j, g j • x ∈ Q := by
  obtain ⟨O, hO, hOQ⟩ := isOpen_induced_iff.1 hQ
  obtain ⟨y, hy⟩ := hne
  have hyO : (y : EuclideanSpace ℝ (Fin n)) ∈ O := by rw [← hOQ] at hy; exact hy
  have hcov : sphere (0 : EuclideanSpace ℝ (Fin n)) √q ⊆ ⋃ g : ratRotations n, {x | g.1 x ∈ O} := by
    intro x hx
    have h1 : ‖x‖ = ‖(y : EuclideanSpace ℝ (Fin n))‖ := by
      rw [mem_sphere_zero_iff_norm.1 hx, mem_sphere_zero_iff_norm.1 (ratSphere_subset y.2)]
    obtain ⟨g, hg, h2⟩ := exists_ratRotation hn h1 (hO.mem_nhds hyO)
    exact mem_iUnion.2 ⟨⟨g, hg⟩, h2⟩
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) √q).elim_finite_subcover _
    (fun g : ratRotations n => hO.preimage g.1.continuous) hcov
  refine ⟨t.card, fun j => (t.equivFin.symm j).1, fun x => ?_⟩
  obtain ⟨g, hg, hx⟩ := mem_iUnion₂.1 (ht (ratSphere_subset x.2))
  refine ⟨t.equivFin ⟨g, hg⟩, ?_⟩
  change (t.equivFin.symm (t.equivFin ⟨g, hg⟩)).1 • x ∈ Q
  rw [Equiv.symm_apply_apply, ← hOQ]
  exact hx

/-- **Expansion on a rational sphere** into a given nonempty relatively open set. -/
theorem exists_sphere_expansion (hn : 3 ≤ n) (hq : 0 < q) (P : Set (ratSphereSpace n q)) {Q : Set (ratSphereSpace n q)}
    (hQ : IsOpen Q) (hne : Q.Nonempty) :
    ∃ (M : ℕ) (u : Fin M × Fin (M + 2) → ratRotations n) (η : ℝ), 0 < η ∧ ExpandsInto P Q u η := by
  classical
  obtain ⟨M, g, hg⟩ := exists_rotation_cover (by omega) hQ hne
  obtain ⟨d, -, hd⟩ := exists_free_rotations hn (Fin (M + 2))
  have hM : 0 < M := by
    obtain ⟨y, -⟩ := hne
    exact (hg y).choose.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hne0 : ∀ x : ratSphereSpace n q, (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun x h => by
    have h1 := x.2.2
    rw [h, norm_zero] at h1
    norm_num at h1
    exact hq.ne h1
  have hcyc : ∀ x : ratSphereSpace n q, IsCyclic ((stabilizer (ratRotations n) x).comap (FreeGroup.lift d)) := fun x => by
    have h1 : stabilizer (ratRotations n) x = stabilizer (ratRotations n) (⟨x.1, x.2.1, hne0 x⟩ : ratPunctured n) := by
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff, Subtype.ext_iff]
      rfl
    rw [h1]
    exact hd.comap _
  refine ⟨M, fun p => g p.1 * d p.2, 1 / M, by positivity, fun F N _ hN => ?_⟩
  -- the images under the free rotations
  let N₁ : Finset (ratSphereSpace n q) := ((Finset.univ : Finset (Fin (M + 2))) ×ˢ F).image fun p => d p.1 • p.2
  have hedges : (M + 2) * F.card ≤ F.card + N₁.card := by
    have h1 := card_edges_le_of_motions (s := d) hcyc (Y := F ∪ N₁) (K := F ×ˢ (Finset.univ : Finset (Fin (M + 2))))
      fun e he => by
        have h2 := (Finset.mem_product.1 he).1
        exact ⟨Finset.mem_union_left _ h2, Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(e.2, e.1), Finset.mem_product.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩)⟩
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at h1
    exact h1.trans (Finset.card_union_le _ _)
  -- each of the covering rotations takes a part of them into `Q`
  have hpart : ∀ j, (N₁.filter fun z => g j • z ∈ Q).card ≤ N.card := fun j => by
    refine Finset.card_le_card_of_injOn (fun z => g j • z) (fun z hz => ?_) fun z _ z' _ h => smul_left_cancel _ h
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.1 hz
    obtain ⟨⟨k, x⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    have h1 := hN x (Finset.mem_product.1 hp).2 (j, k)
    rw [mul_smul] at h1
    exact h1 hz'
  have hsum : N₁.card ≤ M * N.card := by
    have h1 : N₁ ⊆ (Finset.univ : Finset (Fin M)).biUnion fun j => N₁.filter fun z => g j • z ∈ Q := fun z hz => by
      obtain ⟨j, hj⟩ := hg z
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨hz, hj⟩⟩
    calc N₁.card ≤ _ := Finset.card_le_card h1
      _ ≤ ∑ j : Fin M, (N₁.filter fun z => g j • z ∈ Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin M, N.card := Finset.sum_le_sum fun j _ => hpart j
      _ = M * N.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : (M + 1) * F.card ≤ M * N.card := by
    have h2 : (M + 2) * F.card = (M + 1) * F.card + F.card := by ring
    omega
  have h2 : ((M : ℝ) + 1) * F.card ≤ M * N.card := by exact_mod_cast h1
  have h3 : (1 + 1 / (M : ℝ)) * F.card = ((M : ℝ) + 1) * F.card / M := by
    field_simp
  rw [h3, div_le_iff₀ hM']
  linarith

instance : Countable (ratSphereSpace n q) := by
  have h1 : Function.Injective fun x : ratSphereSpace n q => (⟨x.1, x.2.1⟩ : ratPoints (Fin n)) := fun _ _ h =>
    Subtype.ext (Subtype.mk.inj h)
  exact h1.countable

/-- **Any two nonempty clopen subsets of a rational sphere are equidecomposable** by rational rotations, with finitely many
clopen pieces. -/
theorem sphere_equidecomposable (hn : 3 ≤ n) (hq : 0 < q) {P Q : Set (ratSphereSpace n q)} (hP : IsClopen P) (hQ : IsClopen Q)
    (hP0 : P.Nonempty) (hQ0 : Q.Nonempty) : ∃ N, Equidecomposable (ratRotations n) IsClopen P Q N := by
  obtain ⟨M, u, η, hη, hu⟩ := exists_sphere_expansion hn hq P hQ.isOpen hQ0
  obtain ⟨M', u', η', hη', hu'⟩ := exists_sphere_expansion hn hq Q hP.isOpen hP0
  exact ⟨_, equidecomposable_of_expandsInto hP hQ hη hη' hu hu'⟩

end Paper4
