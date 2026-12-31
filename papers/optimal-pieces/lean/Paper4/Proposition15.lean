import Paper1.FreePieces
import Paper4.ClopenHall
import Paper4.EdgeCount

/-!
# Paper 4: three pieces per copy (Section 12.1, Proposition 15)
-/

namespace Paper4

open MulAction Topology

variable {Γ X I : Type*} [Group Γ] [MulAction Γ X]

/-- The count (8) for motions `s i` in a group: if the elements of the free group on the labels that fix a
point always form a cyclic group, then every finite set of edges `x — s i • x` has at most as many edges as
vertices. -/
theorem card_edges_le_of_motions {s : I → Γ}
    (hcyc : ∀ x : X, IsCyclic ((stabilizer Γ x).comap (FreeGroup.lift s))) {Y : Finset X}
    {K : Finset (X × I)} (hK : ∀ e ∈ K, e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y) : K.card ≤ Y.card :=
  card_edges_le_of_motions_of_mem (fun x _ => hcyc x) hK

/-- The elements `s i` freely generate a subgroup `Φ` of `Γ`, and for every point of `X` the elements of
`Φ` that fix it form a cyclic group. -/
structure IsFreeCyclic (s : I → Γ) (X : Type*) [MulAction Γ X] : Prop where
  free : Function.Injective (FreeGroup.lift s)
  cyclic : ∀ x : X, IsCyclic ((stabilizer Γ x ⊓ (FreeGroup.lift s).range : Subgroup Γ))

theorem IsFreeCyclic.comap {s : I → Γ} (h : IsFreeCyclic s X) (x : X) :
    IsCyclic ((stabilizer Γ x).comap (FreeGroup.lift s)) := by
  haveI := h.cyclic x
  let f : (stabilizer Γ x).comap (FreeGroup.lift s) →*
      (stabilizer Γ x ⊓ (FreeGroup.lift s).range : Subgroup Γ) :=
    { toFun := fun g => ⟨FreeGroup.lift s g, g.2, ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  exact isCyclic_of_injective f fun a b e => Subtype.ext (h.free (congrArg Subtype.val e))

/-- Words in free generators with cyclic stabilizers: if they are free, they inherit both properties. -/
theorem IsFreeCyclic.comp {I' : Type*} {s : I → Γ} (h : IsFreeCyclic s X) {w : I' → FreeGroup I}
    (hw : Function.Injective (FreeGroup.lift w)) : IsFreeCyclic (fun i => FreeGroup.lift s (w i)) X := by
  have e : FreeGroup.lift (fun i => FreeGroup.lift s (w i)) = (FreeGroup.lift s).comp (FreeGroup.lift w) := by
    ext i
    simp
  refine ⟨by rw [e]; exact h.free.comp hw, fun x => ?_⟩
  haveI := h.cyclic x
  have hle : (stabilizer Γ x ⊓ (FreeGroup.lift fun i => FreeGroup.lift s (w i)).range : Subgroup Γ) ≤
      stabilizer Γ x ⊓ (FreeGroup.lift s).range := by
    refine inf_le_inf_left _ ?_
    rw [e]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, rfl⟩
  exact isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- **The expansion in Proposition 15.** In the graph with `m ≥ 1` rows of three free motions every finite
one-sided set has at least twice as many neighbors. -/
theorem expands_three {m : ℕ} (hm : 1 ≤ m) {s : Fin m × Fin 3 → Γ} (h : IsFreeCyclic s X) :
    Expands (Set.univ : Set X) (fun _ : Fin m => Set.univ) Prod.fst s (1 + 1) := by
  classical
  constructor
  · intro E Y _ hY
    have h1 := card_edges_le_of_motions (X := X) h.comap (Y := E ∪ Y.image Prod.snd)
      (K := E ×ˢ Finset.univ) fun e he => by
        have h2 := (Finset.mem_product.1 he).1
        exact ⟨Finset.mem_union_left _ h2, Finset.mem_union_right _
          (Finset.mem_image.2 ⟨_, hY _ h2 e.2 trivial, rfl⟩)⟩
    have h3 : (E ∪ Y.image Prod.snd).card ≤ E.card + Y.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    have h4 : E.card * 3 ≤ E.card * (m * 3) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 2 * E.card ≤ Y.card := by omega
    have h6 : (2 * E.card : ℝ) ≤ Y.card := by exact_mod_cast h5
    linarith
  · intro F Z _ hZ
    let ed : (Fin m × X) × Fin 3 → X × (Fin m × Fin 3) := fun p =>
      ((s (p.1.1, p.2))⁻¹ • p.1.2, (p.1.1, p.2))
    have hed : Function.Injective ed := by
      rintro ⟨⟨j, y⟩, r⟩ ⟨⟨j', y'⟩, r'⟩ e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e2
      change j = j' at e3
      change r = r' at e4
      subst e3
      subst e4
      have e5 : y = y' := smul_left_cancel _ e1
      rw [e5]
    have h1 := card_edges_le_of_motions (X := X) h.comap (Y := Z ∪ F.image Prod.snd)
      (K := (F ×ˢ Finset.univ).image ed) fun e he => by
        obtain ⟨⟨q, r⟩, hq, rfl⟩ := Finset.mem_image.1 he
        have h2 := (Finset.mem_product.1 hq).1
        refine ⟨Finset.mem_union_left _ (hZ q h2 (q.1, r) rfl trivial), Finset.mem_union_right _ ?_⟩
        change s (q.1, r) • (s (q.1, r))⁻¹ • q.2 ∈ _
        rw [smul_inv_smul]
        exact Finset.mem_image_of_mem _ h2
    have h3 : (Z ∪ F.image Prod.snd).card ≤ Z.card + F.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    rw [Finset.card_image_of_injective _ hed, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    have h5 : 2 * F.card ≤ Z.card := by omega
    have h6 : (2 * F.card : ℝ) ≤ Z.card := by exact_mod_cast h5
    linarith

/-- **Proposition 15 (three pieces per copy).** A group acts by homeomorphisms on a countable regular
Hausdorff space. If `3 m` elements freely generate a subgroup in which the stabilizer of every point is
cyclic, then the space has a decomposition into `m` copies with these motions, three clopen pieces for each
copy. -/
theorem proposition15 [TopologicalSpace X] [ContinuousConstSMul Γ X] [T2Space X] [RegularSpace X]
    [Countable X] {m : ℕ} (hm : 1 ≤ m) {s : Fin m × Fin 3 → Γ} (h : IsFreeCyclic s X) :
    ∃ P : Fin m × Fin 3 → Set X, IsSolution Set.univ Prod.fst s P ∧ ∀ i, IsClopen (P i) := by
  obtain ⟨P, hP, hc⟩ := clopenHall isClopen_univ (fun _ => isClopen_univ) one_pos (expands_three hm h)
  exact ⟨P, hP.isSolution, hc⟩

/-- **The last sentence of Proposition 15.** If two elements freely generate a subgroup in which every point
stabilizer is cyclic, then there are such motions for every finite index set. -/
theorem exists_isFreeCyclic {a b : Γ} (h : IsFreeCyclic (fun t : Bool => cond t a b) X) (I : Type*)
    [Finite I] : ∃ s : I → Γ, IsFreeCyclic s X := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have h1 := h.comp (Paper1.injective_lift_conjugate n)
  refine ⟨_, h1.comp (w := fun i : I => FreeGroup.of (e i)) ?_⟩
  have h2 : FreeGroup.lift (fun i : I => FreeGroup.of (e i)) = FreeGroup.map e := by
    ext i
    simp
  rw [h2]
  exact FreeGroup.map_injective e.injective

end Paper4
