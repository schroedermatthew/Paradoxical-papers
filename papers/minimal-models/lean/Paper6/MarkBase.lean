import Mathlib.Dynamics.Minimal
import Paper6.MarkGrow
import Paper6.MarkProtected

/-! # Admissible sites, clopen tests and uniform covering radii (§§5.2–6.2) -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes
open scoped Pointwise

variable {Γ B : Type} [Group Γ] [MulAction Γ B] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {M : ℕ → Set Γ} {E : ℕ → Set B} {n i j : ℕ}

def sites (Γ : Type) [Group Γ] [MulAction Γ B] (E : ℕ → Set B) (b : B) (j : ℕ) : Set Γ :=
  {v | v⁻¹ • b ∈ E j}

theorem sites_shift (g : Γ) (b : B) (j : ℕ) (x : Γ) :
    x ∈ sites Γ E (g • b) j ↔ g⁻¹*x ∈ sites Γ E b j := by
  simp [sites,mul_smul]

/-- (E2) suffices to transfer (E1). Equality of all the incidences
implies equality of the sums with multiplicity. -/
theorem incident_transfer {G H : EdgeCounts D} {h : ℕ} {A : Finset Γ}
    (hg : Incident G A h) (e : ∀ v, ∀ x ∈ A, H.mult v x = G.mult v x) :
    Incident H A h := by
  intro v hv
  rw [H.into_finset]
  apply le_trans _ (hg v hv)
  rw [G.into_finset]
  exact le_of_eq (sum_congr rfl (e v))

variable [TopologicalSpace B] [ContinuousConstSMul Γ B]

theorem site_test (he : IsClopen (E i)) (v : Γ) :
    IsClopen {b | v ∈ sites Γ E b i} :=
  he.preimage (continuous_const_smul v⁻¹)

/-- §5.3. The same covering radius applies to every admissibly covered
marking, regardless of the choices at the other scales. -/
theorem covering_radius [CompactSpace B] [MulAction.IsMinimal Γ B] (D : Proper S)
    (he : IsOpen (E i)) (hne : (E i).Nonempty) :
    ∃ e : ℕ, ∀ b : B, ∀ (J : ℕ → Shape Γ) (M : ℕ → Set Γ) (n : ℕ),
      Covers D J M (sites Γ E b) n → i < n →
      ∀ v, ∃ g ∈ M i, D.d v g ≤ (J i).R + e := by
  obtain ⟨F,hF⟩ := IsCompact.exists_finite_cover_smul Γ isCompact_univ he hne
  refine ⟨F.sup (D.d 1),fun b J M n hc hi v => ?_⟩
  obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (v⁻¹ • b)))
  have a : v*u ∈ sites Γ E b i := by
    change (v*u)⁻¹ • b ∈ E i
    rw [mul_inv_rev,mul_smul]
    exact Set.mem_smul_set_iff_inv_smul_mem.mp h
  obtain ⟨g,hg,d⟩ := hc i hi _ a
  have e : D.d v (v*u) ≤ F.sup (D.d 1) := by
    simpa using (D.left v 1 u).trans_le (le_sup (f := D.d 1) hu)
  exact ⟨g,hg,by have := D.triangle v (v*u) g; omega⟩


/-- The new clopen set with C recording the incident edge and base tests.
The remaining tests impose (E3) and the equivalences in (E4). -/
theorem admissible_neighborhood (he : ∀ j < n, IsClopen (E j))
    {b₀ : B} {C : Set B} (hC : IsClopen C) (hb : b₀ ∈ C)
    {A : Finset Γ} {L : Finset (Mark Γ)} (ok : ListOK J n A L)
    (list : ∀ g i, (g,i) ∈ L → g ∈ sites Γ E b₀ i)
    (cov : ListCovers D J (sites Γ E b₀) n A L) :
    ∃ V : Set B, IsClopen V ∧ b₀ ∈ V ∧ V ⊆ C ∧
      (∀ b ∈ V, ∀ g i, (g,i) ∈ L → g ∈ sites Γ E b i) ∧
      (∀ b ∈ V, ∀ j < n, ∀ x ∈ A, ∀ v, D.d x v ≤ T (J j) →
        (v ∈ sites Γ E b j ↔ v ∈ sites Γ E b₀ j)) ∧
      ∀ b ∈ V, ListCovers D J (sites Γ E b) n A L := by
  let F := ⋂ p ∈ L, {b | p.1 ∈ sites Γ E b p.2}
  let W := ⋂ i ∈ range n, ⋂ x ∈ A, ⋂ v ∈ {v | D.d x v ≤ T (J i)},
    {b | v ∈ sites Γ E b i ↔ v ∈ sites Γ E b₀ i}
  have cf : IsClopen F := isClopen_biInter_finset fun p hp =>
    site_test (he _ (ok _ _ hp).1) p.1
  have cw : IsClopen W := by
    refine isClopen_biInter_finset fun i hi => isClopen_biInter_finset fun x _ =>
      (D.finite x (T (J i))).isClopen_biInter fun v _ => ?_
    have ce := site_test (he i (mem_range.mp hi)) v
    by_cases e : v ∈ sites Γ E b₀ i
    · simpa [e] using ce
    · simpa [e,Set.compl_ofPred] using ce.compl
  have mem : b₀ ∈ C ∩ F ∩ W := by
    refine ⟨⟨hb,?_⟩,?_⟩
    · exact Set.mem_iInter₂.mpr fun p hp => list _ _ hp
    · exact Set.mem_iInter₂.mpr fun _ _ => Set.mem_iInter₂.mpr fun _ _ =>
        Set.mem_iInter₂.mpr fun _ _ => Iff.rfl
  have eq (b : B) (h : b ∈ C ∩ F ∩ W) (j : ℕ) (hj : j < n) (x : Γ) (hx : x ∈ A)
      (v : Γ) (d : D.d x v ≤ T (J j)) : v ∈ sites Γ E b j ↔ v ∈ sites Γ E b₀ j :=
    Set.mem_iInter₂.mp (Set.mem_iInter₂.mp
      (Set.mem_iInter₂.mp h.2 j (mem_range.mpr hj)) x hx) v d
  refine ⟨_,(hC.inter cf).inter cw,mem,fun _ h => h.1.1,?_,eq,?_⟩
  · exact fun _ h g i e => Set.mem_iInter₂.mp h.1.2 (g,i) e
  · intro b h j hj v hv x hx d
    exact cov j hj v ((eq b h j hj x hx v (by rwa [D.symm])).mp hv) x hx d

omit [TopologicalSpace B] [ContinuousConstSMul Γ B] in
/-- (15) translated to an arbitrary admissible occurrence. -/
theorem translated15 (cov : ∀ b ∈ E j, ListCovers D J (sites Γ E b) j (J j).B (J j).inner)
    (hi : i < j) {b : B} {g v x : Γ} (hg : g ∈ sites Γ E b j) (hv : v ∈ sites Γ E b i)
    (hx : x ∈ hole J g j) (d : D.d v x ≤ T (J i)) :
    ∃ u, (u,i) ∈ (J j).inner ∧ D.d v (g*u) ≤ (J i).R := by
  obtain ⟨z,hz,rfl⟩ := (mem_hole J _ _ _).mp hx
  have h : g⁻¹*v ∈ sites Γ E (g⁻¹ • b) i := (sites_shift g _ _ _).mp (by simpa)
  obtain ⟨u,hu,hu'⟩ := cov _ hg i hi _ h z hz
    (by rw [← D.left g,mul_inv_cancel_left]; exact d)
  rw [← D.left g,mul_inv_cancel_left] at hu'
  exact ⟨u,hu,hu'⟩

end Paper6
