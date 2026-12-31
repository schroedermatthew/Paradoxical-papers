import Paper4.SphereRows
import Paper4.FreeRotations
import Paper4.SphereCombine
import Paper4.DoubleSolution

/-!
# Paper 4: Theorem 17 (both minima on a sphere)
-/

namespace Paper4

open Metric Topology Set Module

section General

variable {Γ Z Z' ι J : Type*} [Group Γ] [MulAction Γ Z] [MulAction Γ Z'] {B : Set Z} {row : ι → J} {s : ι → Γ} {P : ι → Set Z}

/-- Restriction of a partition to an invariant set. -/
theorem IsSolution.inter (h : IsSolution B row s P) {A : Set Z} (hA : ∀ i (x : Z), s i • x ∈ A ↔ x ∈ A) :
    IsSolution (B ∩ A) row s fun i => P i ∩ A := by
  have hA' : ∀ i (x : Z), (s i)⁻¹ • x ∈ A ↔ x ∈ A := fun i x => by rw [← hA i, smul_inv_smul]
  refine ⟨⟨fun i => inter_subset_inter_left _ (h.subset i), fun x i i' hx hx' => h.disjoint x i i' hx.1 hx'.1,
    fun i x hx => ⟨h.maps i x hx.1, (hA i x).2 hx.2⟩, fun j y hy => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := h.target j y hy.1
    exact ⟨i, ⟨hi, hi', (hA' i y).2 hy.2⟩, fun k hk => hu k ⟨hk.1, hk.2.1⟩⟩
  · obtain ⟨i, hi⟩ := h.cover x hx.1
    exact ⟨i, hi, hx.2⟩

/-- Preimage of a partition under an equivariant map. -/
theorem IsSolution.comap (h : IsSolution B row s P) {f : Z' → Z} (hf : ∀ i x, f (s i • x) = s i • f x) :
    IsSolution (f ⁻¹' B) row s fun i => f ⁻¹' P i := by
  have hf' : ∀ i x, f ((s i)⁻¹ • x) = (s i)⁻¹ • f x := fun i x => by rw [eq_inv_smul_iff, ← hf, smul_inv_smul]
  refine ⟨⟨fun i => preimage_mono (h.subset i), fun x i i' hx hx' => h.disjoint (f x) i i' hx hx', fun i x hx => ?_,
    fun j y hy => ?_⟩, fun x hx => h.cover (f x) hx⟩
  · rw [mem_preimage, hf]
    exact h.maps i (f x) hx
  · obtain ⟨i, ⟨hi, hi'⟩, hu⟩ := h.target j (f y) hy
    refine ⟨i, ⟨hi, by rw [mem_preimage, hf']; exact hi'⟩, fun k hk => hu k ⟨hk.1, ?_⟩⟩
    have h1 := hk.2
    rwa [mem_preimage, hf'] at h1

/-- `B` can be cut into `N` nonempty good pieces that `k` different motions rearrange into `m` copies of `B`. -/
def HasSolutionWith (Γ : Type*) [Group Γ] [MulAction Γ Z] (B : Set Z) (good : Set Z → Prop) (m N k : ℕ) : Prop :=
  ∃ (row : Fin N → Fin m) (s : Fin N → Γ) (P : Fin N → Set Z),
    IsSolution B row s P ∧ (∀ i, (P i).Nonempty ∧ good (P i)) ∧ (range s).ncard = k

/-- The pieces can have any finite index set. -/
theorem IsSolution.hasSolutionWith [Finite ι] {m : ℕ} {row : ι → Fin m} (h : IsSolution B row s P) {good : Set Z → Prop}
    (hP : ∀ i, (P i).Nonempty ∧ good (P i)) : HasSolutionWith Γ B good m (Nat.card ι) (range s).ncard := by
  let e := (Finite.equivFin ι).symm
  exact ⟨_, _, _, h.reindex e (Equiv.refl _), fun i => hP _, congrArg Set.ncard (e.surjective.range_comp s)⟩

/-- A decomposition with the least number of pieces gives the number `minPieces`. -/
theorem HasSolutionWith.minPieces_eq {good : Set Z → Prop} {m N k : ℕ} (h : HasSolutionWith Γ B good m N k)
    (h' : ∀ N' k', HasSolutionWith Γ B good m N' k' → N ≤ N') : minPieces Γ B good m = N := by
  obtain ⟨row, s, P, h1, h2, -⟩ := h
  refine le_antisymm (minPieces_le ⟨row, s, P, h1, h2⟩) (le_minPieces fun N' h3 => ?_)
  obtain ⟨row', s', P', h4, h5⟩ := h3
  exact_mod_cast h' N' _ ⟨row', s', P', h4, h5, rfl⟩

end General

variable {n m : ℕ} {q : ℝ} {ι J : Type*} {row : ι → J}
  {s : ι → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} {P : ι → Set (EuclideanSpace ℝ (Fin n))}

section Lower

theorem sphere_invariant (r : ℝ) (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, g x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := fun x hx => by
  rw [mem_sphere_zero_iff_norm] at *
  rw [g.norm_map, hx]

/-- The images of every copy cover the rational points of the sphere, and these are dense. The motions need not be rational. -/
theorem IsPacking.sphereRows (hn : 2 ≤ n) (hX : (ratSphere n q).Nonempty) (h : IsPacking (ratSphere n q) row s P)
    (hP : ∀ i, ∃ O, IsOpen O ∧ O ∩ ratSphere n q = P i) : SphereRows √q (ratSphere n q) row s P where
  subset := ratSphere_subset
  isOpen := hP
  disjoint := h.disjoint
  dense := (sphere_subset_closure hn hX).trans (closure_mono fun y hy j => by
    obtain ⟨i, hi, -⟩ := h.target j y hy
    exact ⟨i, hi⟩)

/-- **Theorem 17 (b).** Suppose that disjoint relatively open sets of rational points of the sphere are rearranged by rotations
into at least two copies of the set of all rational points. Then every copy has at least three nonempty pieces. The pieces need
not cover the set, and the rotations need not be rational. -/
theorem theorem17_b (hn : 2 ≤ n) (hX : (ratSphere n q).Nonempty) [Finite ι] [Nontrivial J]
    (h : IsPacking (ratSphere n q) row s P) (hP : ∀ i, ∃ O, IsOpen O ∧ O ∩ ratSphere n q = P i) (j : J) :
    3 ≤ Nat.card {i // row i = j ∧ (P i).Nonempty} :=
  (h.sphereRows hn hX hP).three_le (hX.mono ratSphere_subset) j

/-- **Theorem 17 (c), the lower bound.** The nonempty pieces are moved by at least `m + 2` different rotations for `m ≥ 2` copies. -/
theorem theorem17_c_lower (hn : 2 ≤ n) (hX : (ratSphere n q).Nonempty) [Finite ι] [Finite J] [Nontrivial J]
    (h : IsPacking (ratSphere n q) row s P) (hP : ∀ i, ∃ O, IsOpen O ∧ O ∩ ratSphere n q = P i) :
    Nat.card J + 2 ≤ (s '' {i | (P i).Nonempty}).ncard :=
  (h.sphereRows hn hX hP).card_motions (hX.mono ratSphere_subset)

/-- Three pieces for each copy and `m + 2` different rotations, as bounds for the numbers. -/
theorem bounds_of_rows {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {N : ℕ} {row : Fin N → Fin m}
    {s : Fin N → Γ} {P : Fin N → Set (EuclideanSpace ℝ (Fin n))} (h₁ : ∀ j, 3 ≤ Nat.card {i // row i = j ∧ (P i).Nonempty})
    (h₂ : Nat.card (Fin m) + 2 ≤ ((fun i => (s i).1) '' {i | (P i).Nonempty}).ncard) : 3 * m ≤ N ∧ m + 2 ≤ (range s).ncard := by
  constructor
  · have h3 := card_eq_sum_rows row
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
    have h4 : ∀ j, 3 ≤ Nat.card {i // row i = j} := fun j => (h₁ j).trans
      (Nat.card_le_card_of_injective (fun i => ⟨i.1, i.2.1⟩) fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    rw [h3]
    calc 3 * m = ∑ _j : Fin m, 3 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => h4 j
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h₂
    refine h₂.trans ?_
    rw [← ncard_image_of_injective (range s) Subtype.val_injective]
    refine ncard_le_ncard ?_ (toFinite _)
    rintro _ ⟨i, -, rfl⟩
    exact ⟨s i, ⟨i, rfl⟩, rfl⟩

/-- Relative openness in the subspace and in the sense of open sets of the whole space. -/
theorem exists_open_of_isOpen {A X : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ X) (h : IsOpen ((↑) ⁻¹' A : Set X)) :
    ∃ O, IsOpen O ∧ O ∩ X = A := by
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 h
  refine ⟨O, hO, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact (Set.ext_iff.1 hO' ⟨x, hx'⟩).1 hx
  · intro hx
    exact ⟨(Set.ext_iff.1 hO' ⟨x, hA hx⟩).2 hx, hA hx⟩

end Lower

section Upper

/-- Clopen partitions of the set of all nonzero rational points give partitions of all rational spheres. -/
theorem ratSphere_solution {ι J : Type*} {row : ι → J} {s : ι → ratRotations n} {P : ι → Set (ratPunctured n)}
    (h : IsSolution univ row s P) (hP : ∀ i, IsClopen (P i)) (hq : 0 < q) :
    ∃ P' : ι → Set (EuclideanSpace ℝ (Fin n)), IsSolution (ratSphere n q) row s P' ∧
      ∀ i, IsClopen ((↑) ⁻¹' P' i : Set (ratSphere n q)) := by
  have hne : ∀ x ∈ ratSphere n q, x ≠ 0 := by
    rintro x hx rfl
    have h1 := hx.2
    rw [norm_zero] at h1
    norm_num at h1
    exact hq.ne h1
  have h1 := (h.map (f := ((↑) : ratPunctured n → EuclideanSpace ℝ (Fin n))) (s := s) Subtype.val_injective
    fun _ _ => rfl).inter (A := ratSphere n q) fun i x => ratSphere_smul (s i) x
  have h2 : ((↑) : ratPunctured n → EuclideanSpace ℝ (Fin n)) '' univ ∩ ratSphere n q = ratSphere n q := by
    refine inter_eq_right.2 fun x hx => ⟨⟨x, hx.1, hne x hx⟩, mem_univ _, rfl⟩
  rw [h2] at h1
  refine ⟨_, h1, fun i => ?_⟩
  let k : ratSphere n q → ratPunctured n := fun x => ⟨x.1, x.2.1, hne x.1 x.2⟩
  have hk : Continuous k := continuous_subtype_val.subtype_mk _
  have h3 : ((↑) ⁻¹' (((↑) : ratPunctured n → EuclideanSpace ℝ (Fin n)) '' P i ∩ ratSphere n q) : Set (ratSphere n q)) =
      k ⁻¹' P i := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, e⟩, -⟩
      have h4 : k x = y := Subtype.ext e.symm
      rw [mem_preimage, h4]
      exact hy
    · intro hx
      exact ⟨⟨k x, hx, rfl⟩, x.2⟩
  rw [h3]
  exact (hP i).preimage hk

/-- **Theorem 17 (a).** Three rational rotations for each copy, all different, work for all rational spheres at once. -/
theorem theorem17_a (hn : 3 ≤ n) (hm : 1 ≤ m) : ∃ s : Fin m × Fin 3 → ratRotations n, Function.Injective s ∧
    ∀ q : ℝ, 0 < q → ∃ P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsSolution (ratSphere n q) Prod.fst s P ∧
      ∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratSphere n q)) := by
  obtain ⟨d, -, hd⟩ := exists_free_rotations hn (Fin m × Fin 3)
  obtain ⟨P, hP, hP'⟩ := proposition15 hm hd
  exact ⟨d, hd.injective, fun q hq => ratSphere_solution hP hP' hq⟩

theorem ratSphere_one_nonempty (hn : 1 ≤ n) : (ratSphere n 1).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, fun i => ?_, by simp⟩
  by_cases h : i = ⟨0, by omega⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

/-- For `n ≥ 3` and `m ≥ 2` there is one list of three rational rotations for each copy, with only `m + 2` different
rotations, such that all rational spheres and the real unit sphere have partitions for this list. -/
theorem exists_common_list (hn : 3 ≤ n) (hm : 2 ≤ m) : ∃ s : Fin m × Fin 3 → ratRotations n, (range s).ncard = m + 2 ∧
    (∀ q : ℝ, 0 < q → ∃ P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsSolution (ratSphere n q) Prod.fst s P ∧
      ∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratSphere n q))) ∧
    ∃ P : Fin m × Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      IsSolution (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) Prod.fst s P := by
  obtain ⟨d, hd', hd⟩ := exists_free_rotations hn (Fin 2 ⊕ Fin m)
  obtain ⟨P, hP, hP'⟩ := proposition15_common hm hd
  have hall : ∀ q : ℝ, 0 < q → ∃ P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n)),
      IsSolution (ratSphere n q) Prod.fst (commonMotions d) P ∧
        ∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratSphere n q)) := fun q hq => ratSphere_solution hP hP' hq
  refine ⟨commonMotions d, ncard_range_commonMotions (by omega) hd.injective, hall, ?_⟩
  obtain ⟨Q, hQ⟩ := solution_common hm hd'
  have hne : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun x h => by
    have h1 := mem_sphere_zero_iff_norm.1 x.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨_, hQ.comap (f := fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => (⟨x.1, hne x⟩ : punctured n))
    fun _ _ => rfl⟩

/-- With only three pieces for each copy, no piece is empty. -/
theorem forall_nonempty_of_three {Z : Type*} {P : Fin m × Fin 3 → Set Z}
    (h : ∀ j : Fin m, 3 ≤ Nat.card {i : Fin m × Fin 3 // i.1 = j ∧ (P i).Nonempty}) (i : Fin m × Fin 3) : (P i).Nonempty := by
  by_contra hi
  have h1 : Nat.card {i' : Fin m × Fin 3 // i'.1 = i.1 ∧ (P i').Nonempty} ≤ Nat.card {k : Fin 3 // k ≠ i.2} := by
    refine Nat.card_le_card_of_injective (fun i' => ⟨i'.1.2, fun e => hi ?_⟩) fun a a' e => ?_
    · have h2 : i'.1 = i := Prod.ext i'.2.1 e
      rw [← h2]
      exact i'.2.2
    · exact Subtype.ext (Prod.ext (a.2.1.trans a'.2.1.symm) (congrArg Subtype.val e))
  have h2 : Nat.card {k : Fin 3 // k ≠ i.2} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have h3 := h i.1
  omega

/-- **Theorem 17 (c).** Only `m + 2` different rational rotations are needed, with three pieces for each copy. No piece is empty, so all
these rotations are used, and one decomposition has the least number of pieces and the least number of rotations. -/
theorem theorem17_c (hn : 3 ≤ n) (hm : 2 ≤ m) : ∃ s : Fin m × Fin 3 → ratRotations n, (range s).ncard = m + 2 ∧
    ∀ q : ℝ, 0 < q → ∃ P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsSolution (ratSphere n q) Prod.fst s P ∧
      (∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratSphere n q))) ∧ ((ratSphere n q).Nonempty → ∀ i, (P i).Nonempty) := by
  obtain ⟨s, hs, h, -⟩ := exists_common_list hn hm
  refine ⟨s, hs, fun q hq => ?_⟩
  obtain ⟨P, hP, hP'⟩ := h q hq
  refine ⟨P, hP, hP', fun hX => forall_nonempty_of_three fun j => ?_⟩
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  have h1 : IsSolution (ratSphere n q) Prod.fst (fun i => (s i).1) P := hP.congr_smul fun _ _ => rfl
  exact theorem17_b (by omega) hX h1.toIsPacking (fun i => exists_open_of_isOpen (hP.subset i) (hP' i).isOpen) j

/-- A solution for a list of rational rotations is a solution for every larger group. -/
theorem hasSolutionWith_of_le {X : Set (EuclideanSpace ℝ (Fin n))} {s : Fin m × Fin 3 → ratRotations n}
    {P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (h : IsSolution X Prod.fst s P) (hs : (range s).ncard = m + 2)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hΓ : ratRotations n ≤ Γ)
    {good : Set (EuclideanSpace ℝ (Fin n)) → Prop} (hP : ∀ i, (P i).Nonempty ∧ good (P i)) :
    HasSolutionWith Γ X good m (3 * m) (m + 2) := by
  have h1 : IsSolution X Prod.fst (fun i => Subgroup.inclusion hΓ (s i)) P := h.congr_smul fun _ _ => rfl
  have h2 := h1.hasSolutionWith hP
  rwa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm m 3, range_comp',
    ncard_image_of_injective _ (Subgroup.inclusion_injective hΓ), hs] at h2

/-- **Theorem 17, the conclusion.** Let `m ≥ 2`. One decomposition of the set of rational points of the sphere into `m` copies has
`3 m` pieces and `m + 2` different rotations, and no decomposition has fewer pieces or fewer rotations. The lower bounds hold for
relatively open pieces, and the decomposition has relatively clopen pieces. So this is true for both kinds of pieces and for
everything in between, and for every group of linear isometries that contains the rational rotations. -/
theorem theorem17 (hn : 3 ≤ n) (hm : 2 ≤ m) (hq : 0 < q) (hX : (ratSphere n q).Nonempty)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hΓ : ratRotations n ≤ Γ)
    {good : Set (EuclideanSpace ℝ (Fin n)) → Prop} (h₁ : ∀ A, IsClopen ((↑) ⁻¹' A : Set (ratSphere n q)) → good A)
    (h₂ : ∀ A, good A → IsOpen ((↑) ⁻¹' A : Set (ratSphere n q))) :
    HasSolutionWith Γ (ratSphere n q) good m (3 * m) (m + 2) ∧
      ∀ N k, HasSolutionWith Γ (ratSphere n q) good m N k → 3 * m ≤ N ∧ m + 2 ≤ k := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  constructor
  · obtain ⟨s, hs, h⟩ := theorem17_c hn hm
    obtain ⟨P, hP, hP', hne⟩ := h q hq
    exact hasSolutionWith_of_le hP hs hΓ fun i => ⟨hne hX i, h₁ _ (hP' i)⟩
  · rintro N _ ⟨row, s, P, hP, hP', rfl⟩
    have h1 : IsSolution (ratSphere n q) row (fun i => (s i).1) P := hP.congr_smul fun _ _ => rfl
    have h3 : ∀ i, ∃ O, IsOpen O ∧ O ∩ ratSphere n q = P i := fun i => exists_open_of_isOpen (hP.subset i) (h₂ _ (hP' i).2)
    exact bounds_of_rows (theorem17_b (by omega) hX h1.toIsPacking h3) (theorem17_c_lower (by omega) hX h1.toIsPacking h3)

/-- **The least number of pieces of a rational sphere is `3 m`.** -/
theorem minPieces_ratSphere (hn : 3 ≤ n) (hm : 2 ≤ m) (hq : 0 < q) (hX : (ratSphere n q).Nonempty)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hΓ : ratRotations n ≤ Γ)
    {good : Set (EuclideanSpace ℝ (Fin n)) → Prop} (h₁ : ∀ A, IsClopen ((↑) ⁻¹' A : Set (ratSphere n q)) → good A)
    (h₂ : ∀ A, good A → IsOpen ((↑) ⁻¹' A : Set (ratSphere n q))) :
    minPieces Γ (ratSphere n q) good m = (3 * m : ℕ) := by
  obtain ⟨h3, h4⟩ := theorem17 hn hm hq hX hΓ h₁ h₂
  exact h3.minPieces_eq fun N k h => (h4 N k h).1

end Upper

section Real

variable {r : ℝ}

instance (n : ℕ) (r : ℝ) : ContinuousConstSMul (ratRotations n) (sphere (0 : EuclideanSpace ℝ (Fin n)) r) :=
  ⟨fun g => continuous_const_smul g.1⟩

/-- The rational points are dense in the sphere, as a statement in the space of all points of the sphere. -/
theorem dense_ratSphere (hn : 2 ≤ n) (hX : (ratSphere n q).Nonempty) :
    Dense ((↑) ⁻¹' ratSphere n q : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) √q)) := by
  intro z
  refine mem_closure_iff.2 fun N hN hzN => ?_
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hN
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 (sphere_subset_closure hn hX z.2) O hO hzN
  exact ⟨⟨y, ratSphere_subset hy⟩, hyO, hy⟩

/-- **From the rational points to the whole sphere** (after Theorem 17). Let the pieces `P i` be as in Theorem 17 (a), and let `W i` be
the interior of the closure of `P i` in the sphere. The sets `W i` are open and pairwise disjoint, they meet the set of rational points
in the pieces, and their union is dense. For every copy the images of its sets `W i` are pairwise disjoint too, and their union is
dense. -/
theorem sphere_open_decomposition (hn : 2 ≤ n) (hX : (ratSphere n q).Nonempty) {s : ι → ratRotations n}
    (h : IsSolution (ratSphere n q) row s P) (hP : ∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratSphere n q)))
    {W : ι → Set (sphere (0 : EuclideanSpace ℝ (Fin n)) √q)} (hW : ∀ i, W i = interior (closure ((↑) ⁻¹' P i))) :
    (∀ i, IsOpen (W i) ∧ W i ∩ (↑) ⁻¹' ratSphere n q = (↑) ⁻¹' P i) ∧ (∀ i i' x, x ∈ W i → x ∈ W i' → i = i') ∧ Dense (⋃ i, W i) ∧
      (∀ i i' y, row i = row i' → (s i)⁻¹ • y ∈ W i → (s i')⁻¹ • y ∈ W i' → i = i') ∧
      ∀ j, Dense {y | ∃ i, row i = j ∧ (s i)⁻¹ • y ∈ W i} := by
  obtain rfl : W = fun i => interior (closure ((↑) ⁻¹' P i)) := funext hW
  let Z := sphere (0 : EuclideanSpace ℝ (Fin n)) √q
  have h1 : IsSolution ((↑) ⁻¹' ratSphere n q : Set Z) row s fun i => ((↑) ⁻¹' P i : Set Z) :=
    h.comap (f := ((↑) : Z → EuclideanSpace ℝ (Fin n))) fun _ _ => rfl
  refine open_decomposition (dense_ratSphere hn hX) (fun i x => ratSphere_smul (s i) (x : EuclideanSpace ℝ (Fin n))) h1 fun i => ?_
  let k : ((↑) ⁻¹' ratSphere n q : Set Z) → ratSphere n q := fun x => ⟨x.1.1, x.2⟩
  exact (hP i).preimage ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ : Continuous k)

/-- **The real sphere.** Pieces with the property of Baire can be replaced by disjoint relatively open sets that differ from them by meager
sets. Outside a meager set a point lies in the image of a piece exactly when it lies in the image of the open set. So the points that lie
in an image for every copy are dense. If a piece is empty, so is its open set. -/
theorem exists_sphereRows_of_baire [Finite ι]
    (h : IsPacking (sphere (0 : EuclideanSpace ℝ (Fin n)) r) row s P)
    (hP : ∀ i, BaireMeasurableSet ((↑) ⁻¹' P i : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r))) :
    ∃ W, SphereRows r (sphere 0 r) row s W ∧ ∀ i, (W i).Nonempty → (P i).Nonempty := by
  let Z := sphere (0 : EuclideanSpace ℝ (Fin n)) r
  choose U hU hPU using fun i => (hP i).residualEq_isOpen
  let e : ι → Set Z := fun i => {x | ¬((x : EuclideanSpace ℝ (Fin n)) ∈ P i ↔ x ∈ U i)}
  have he : ∀ i, IsMeagre (e i) := fun i => by
    change (e i)ᶜ ∈ residual Z
    filter_upwards [hPU i] with x hx
    exact not_not.2 hx
  have hval : ∀ i, ∃ O, IsOpen O ∧ ∀ x : Z, (x : EuclideanSpace ℝ (Fin n)) ∈ O ↔ x ∈ U i := fun i => by
    obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (hU i)
    exact ⟨O, hO, fun x => Set.ext_iff.1 hO' x⟩
  choose O hO hOU using hval
  refine ⟨fun i => O i ∩ sphere 0 r, ⟨subset_rfl, fun i => ⟨O i, hO i, rfl⟩, ?_, fun x hx => ?_⟩, ?_⟩
  · intro x i i' hx hx'
    by_contra hii
    refine not_isMeagre_of_isOpen ((hU i).inter (hU i')) ⟨⟨x, hx.2⟩, (hOU i _).1 hx.1, (hOU i' _).1 hx'.1⟩
      (((he i).union (he i')).mono ?_)
    rintro y ⟨hy, hy'⟩
    by_contra h2
    simp only [e, mem_union, mem_setOf_eq, not_or, not_not] at h2
    exact hii (h.disjoint y i i' (h2.1.2 hy) (h2.2.2 hy'))
  · refine mem_closure_iff.2 fun N hN hxN => ?_
    have h2 : IsMeagre (⋃ i, {y : Z | (s i)⁻¹ • y ∈ e i}) :=
      isMeagre_iUnion fun i => (he i).preimage_of_isOpenMap (continuous_const_smul _) (isOpenMap_smul _)
    -- a point of `N` outside the meager set
    obtain ⟨z, hz, hz'⟩ : ∃ z : Z, (z : EuclideanSpace ℝ (Fin n)) ∈ N ∧ z ∉ ⋃ i, {y : Z | (s i)⁻¹ • y ∈ e i} := by
      by_contra hno
      push Not at hno
      exact not_isMeagre_of_isOpen (hN.preimage continuous_subtype_val) ⟨(⟨x, hx⟩ : Z), hxN⟩ (h2.mono fun z hz => hno z hz)
    refine ⟨z, hz, fun j => ?_⟩
    obtain ⟨i, ⟨hi, hi'⟩, -⟩ := h.target j z.1 z.2
    refine ⟨i, hi, ?_, sphere_invariant r _ _ z.2⟩
    have h3 : (s i)⁻¹ • z ∉ e i := fun h3 => hz' (mem_iUnion.2 ⟨i, h3⟩)
    exact (hOU i ((s i)⁻¹ • z)).2 ((not_not.1 h3).1 hi')
  · rintro i ⟨x, hx, hx'⟩
    by_contra hno
    refine not_isMeagre_of_isOpen (hU i) ⟨⟨x, hx'⟩, (hOU i _).1 hx⟩ ((he i).mono ?_)
    intro y hy hiff
    exact hno ⟨y, hiff.2 hy⟩

/-- **At least three pieces for each copy of a real sphere**, if the pieces have the property of Baire. -/
theorem sphere_three_le (hr : 0 < r) (hn : 1 ≤ n) [Finite ι] [Nontrivial J]
    (h : IsPacking (sphere (0 : EuclideanSpace ℝ (Fin n)) r) row s P)
    (hP : ∀ i, BaireMeasurableSet ((↑) ⁻¹' P i : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r))) (j : J) :
    3 ≤ Nat.card {i // row i = j ∧ (P i).Nonempty} := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨W, hW, hWP⟩ := exists_sphereRows_of_baire h hP
  exact (hW.three_le (NormedSpace.sphere_nonempty.2 hr.le) j).trans (Nat.card_le_card_of_injective
    (fun i => ⟨i.1, i.2.1, hWP _ i.2.2⟩) fun _ _ e => Subtype.ext (Subtype.mk.inj e))

/-- **At least `m + 2` different rotations** are used for `m ≥ 2` copies of a real sphere. -/
theorem sphere_card_motions (hr : 0 < r) (hn : 1 ≤ n) [Finite ι] [Finite J] [Nontrivial J]
    (h : IsPacking (sphere (0 : EuclideanSpace ℝ (Fin n)) r) row s P)
    (hP : ∀ i, BaireMeasurableSet ((↑) ⁻¹' P i : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r))) :
    Nat.card J + 2 ≤ (s '' {i | (P i).Nonempty}).ncard := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨W, hW, hWP⟩ := exists_sphereRows_of_baire h hP
  exact (hW.card_motions (NormedSpace.sphere_nonempty.2 hr.le)).trans
    (ncard_le_ncard (image_mono fun i hi => hWP i hi) (toFinite _))

/-- **Both minima on real spheres.** The same `m + 2` rational rotations work for all rational spheres with clopen pieces and for
all real spheres around zero with pieces that have the property of Baire. -/
theorem exists_sphere_solution (hn : 3 ≤ n) (hm : 2 ≤ m) : ∃ s : Fin m × Fin 3 → ratRotations n, (range s).ncard = m + 2 ∧
    (∀ q : ℝ, 0 < q → ∃ P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsSolution (ratSphere n q) Prod.fst s P ∧
      ∀ i, IsClopen ((↑) ⁻¹' P i : Set (ratSphere n q))) ∧
    ∀ r : ℝ, 0 < r → ∃ P : Fin m × Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsSolution (sphere 0 r) Prod.fst s P ∧
      ∀ i, BaireMeasurableSet ((↑) ⁻¹' P i : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r)) := by
  obtain ⟨s, hs, hrat, C', hC'⟩ := exists_common_list hn hm
  refine ⟨s, hs, hrat, fun r hr => ?_⟩
  -- first the unit sphere
  obtain ⟨Q, hQ, hQ'⟩ := hrat 1 one_pos
  let Z := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let D : Set Z := (↑) ⁻¹' ratSphere n 1
  have hD : Dense D := by
    have h1 := dense_ratSphere (n := n) (by omega) (ratSphere_one_nonempty (by omega))
    rwa [Real.sqrt_one] at h1
  have h1 : IsSolution D Prod.fst s fun i => ((↑) ⁻¹' Q i : Set Z) := hQ.comap (f := ((↑) : Z → EuclideanSpace ℝ (Fin n)))
    fun _ _ => rfl
  obtain ⟨P, hP, hP'⟩ := combine_univ hD (fun i x => ratSphere_smul (s i) (x : EuclideanSpace ℝ (Fin n))) h1 (fun i => by
    obtain ⟨O, hO, hO'⟩ := exists_open_of_isOpen (hQ.subset i) (hQ' i).isOpen
    exact ⟨(↑) ⁻¹' O, hO.preimage continuous_subtype_val, by rw [← preimage_inter, hO']⟩) hC'
  -- then change the radius
  have hinv : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, r⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro y hy
    rw [mem_sphere_zero_iff_norm] at *
    rw [norm_smul, hy, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have h2 := hP.map (f := fun x : Z => r • (x : EuclideanSpace ℝ (Fin n))) (s := s)
    (fun x y h => Subtype.ext (smul_right_injective _ hr.ne' h)) fun i x => ((s i).1.map_smul r x.1).symm
  have h3 : (fun x : Z => r • (x : EuclideanSpace ℝ (Fin n))) '' univ = sphere 0 r := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_of_nonneg hr.le]
    · intro hy
      exact ⟨⟨_, hinv y hy⟩, mem_univ _, smul_inv_smul₀ hr.ne' y⟩
  rw [h3] at h2
  refine ⟨_, h2, fun i => ?_⟩
  -- the change of the radius as a homeomorphism
  have hinv' : ∀ x : Z, r • (x : EuclideanSpace ℝ (Fin n)) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := fun x => by
    rw [← h3]
    exact ⟨x, mem_univ _, rfl⟩
  let φ : sphere (0 : EuclideanSpace ℝ (Fin n)) r ≃ₜ Z :=
    { toFun := fun y => ⟨r⁻¹ • y.1, hinv y.1 y.2⟩
      invFun := fun x => ⟨r • x.1, hinv' x⟩
      left_inv := fun y => Subtype.ext (smul_inv_smul₀ hr.ne' y.1)
      right_inv := fun x => Subtype.ext (inv_smul_smul₀ hr.ne' x.1)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.const_smul r⁻¹) fun y => hinv y.1 y.2
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.const_smul r) hinv' }
  have h4 : ((↑) ⁻¹' ((fun x : Z => r • (x : EuclideanSpace ℝ (Fin n))) '' P i) :
      Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r)) = φ ⁻¹' P i := by
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      have h5 : φ y = x := Subtype.ext (by
        change r⁻¹ • y.1 = x.1
        rw [← e]
        exact inv_smul_smul₀ hr.ne' x.1)
      rw [mem_preimage, h5]
      exact hx
    · intro hy
      exact ⟨φ y, hy, smul_inv_smul₀ hr.ne' y.1⟩
  rw [h4]
  exact (hP' i).preimage φ.continuous φ.isOpenMap

/-- **Both minima on a real sphere** (after Theorem 17), for pieces with the property of Baire. Let `m ≥ 2`. One decomposition of the
sphere into `m` copies has `3 m` pieces and `m + 2` different rotations, and no decomposition has fewer pieces or fewer rotations. -/
theorem theorem17_real (hn : 3 ≤ n) (hm : 2 ≤ m) (hr : 0 < r)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hΓ : ratRotations n ≤ Γ) :
    HasSolutionWith Γ (sphere (0 : EuclideanSpace ℝ (Fin n)) r)
        (fun A => BaireMeasurableSet ((↑) ⁻¹' A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r))) m (3 * m) (m + 2) ∧
      ∀ N k, HasSolutionWith Γ (sphere (0 : EuclideanSpace ℝ (Fin n)) r)
        (fun A => BaireMeasurableSet ((↑) ⁻¹' A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r))) m N k → 3 * m ≤ N ∧ m + 2 ≤ k := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  constructor
  · obtain ⟨s, hs, -, h⟩ := exists_sphere_solution hn hm
    obtain ⟨P, hP, hP'⟩ := h r hr
    have h1 : IsSolution (sphere 0 r) Prod.fst (fun i => (s i).1) P := hP.congr_smul fun _ _ => rfl
    exact hasSolutionWith_of_le hP hs hΓ fun i =>
      ⟨forall_nonempty_of_three (sphere_three_le hr (by omega) h1.toIsPacking hP') i, hP' i⟩
  · rintro N _ ⟨row, s, P, hP, hP', rfl⟩
    have h1 : IsSolution (sphere 0 r) row (fun i => (s i).1) P := hP.congr_smul fun _ _ => rfl
    exact bounds_of_rows (sphere_three_le hr (by omega) h1.toIsPacking fun i => (hP' i).2)
      (sphere_card_motions hr (by omega) h1.toIsPacking fun i => (hP' i).2)

/-- **The least number of pieces of a real sphere is `3 m`**, for pieces with the property of Baire. -/
theorem minPieces_sphere (hn : 3 ≤ n) (hm : 2 ≤ m) (hr : 0 < r)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hΓ : ratRotations n ≤ Γ) :
    minPieces Γ (sphere (0 : EuclideanSpace ℝ (Fin n)) r)
      (fun A => BaireMeasurableSet ((↑) ⁻¹' A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) r))) m = (3 * m : ℕ) := by
  obtain ⟨h3, h4⟩ := theorem17_real hn hm hr hΓ
  exact h3.minPieces_eq fun N k h => (h4 N k h).1

end Real

end Paper4
