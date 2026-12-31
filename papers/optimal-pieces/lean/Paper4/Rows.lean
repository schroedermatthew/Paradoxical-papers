import Mathlib.Data.ENat.Lattice
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Paper 4: rows, pieces and the number of pieces (Section 1.1)
-/

namespace Paper4

variable {Γ Z ι J : Type*} [Group Γ] [MulAction Γ Z]

/-- **Rows of pieces.** The pieces `P i` are pairwise disjoint subsets of `B`. The piece `P i` belongs to
the row `row i` and is moved by `s i`. In each row the images partition `B`. The pieces need not cover
`B`. -/
structure IsPacking (B : Set Z) (row : ι → J) (s : ι → Γ) (P : ι → Set Z) : Prop where
  subset : ∀ i, P i ⊆ B
  disjoint : ∀ x i i', x ∈ P i → x ∈ P i' → i = i'
  maps : ∀ i, ∀ x ∈ P i, s i • x ∈ B
  target : ∀ j, ∀ y ∈ B, ∃! i, row i = j ∧ (s i)⁻¹ • y ∈ P i

/-- **A solution of (1)**, with one copy of `B` for each `j`. The pieces `P i` partition `B`, and for each
`j` the images `s i • P i` of the pieces in row `j` partition `B`. -/
structure IsSolution (B : Set Z) (row : ι → J) (s : ι → Γ) (P : ι → Set Z) : Prop
    extends IsPacking B row s P where
  cover : ∀ x ∈ B, ∃ i, x ∈ P i

variable {B : Set Z} {row : ι → J} {s : ι → Γ} {P : ι → Set Z}

theorem IsSolution.source (h : IsSolution B row s P) {x : Z} (hx : x ∈ B) : ∃! i, x ∈ P i := by
  obtain ⟨i, hi⟩ := h.cover x hx
  exact ⟨i, hi, fun i' hi' => h.disjoint x i' i hi' hi⟩

/-- The two partitions in (1), with images instead of preimages. -/
theorem isSolution_iff : IsSolution B row s P ↔
    ((∀ i, P i ⊆ B) ∧ ∀ x ∈ B, ∃! i, x ∈ P i) ∧
      ∀ j, (∀ i, row i = j → (fun x => s i • x) '' P i ⊆ B) ∧
        ∀ y ∈ B, ∃! i, row i = j ∧ y ∈ (fun x => s i • x) '' P i := by
  have himg : ∀ i y, y ∈ (fun x => s i • x) '' P i ↔ (s i)⁻¹ • y ∈ P i := fun i y =>
    ⟨fun ⟨x, hx, e⟩ => by rw [← e]; simpa using hx, fun h => ⟨_, h, smul_inv_smul _ _⟩⟩
  constructor
  · intro h
    refine ⟨⟨h.subset, fun x hx => h.source hx⟩, fun j => ⟨?_, fun y hy => ?_⟩⟩
    · rintro i _ _ ⟨x, hx, rfl⟩
      exact h.maps i x hx
    · simp only [himg]
      exact h.target j y hy
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun x i i' hi hi' => (h2 x (h1 i hi)).unique hi hi', fun i x hx => ?_, fun j y hy => ?_⟩,
      fun x hx => (h2 x hx).exists⟩
    · exact (h3 (row i)).1 i rfl ⟨x, hx, rfl⟩
    · have := (h3 j).2 y hy
      simp only [himg] at this
      exact this

/-- `B` can be cut into `n` nonempty good pieces that motions rearrange into `m` copies of `B`. -/
def HasSolution (Γ : Type*) [Group Γ] [MulAction Γ Z] (B : Set Z) (good : Set Z → Prop) (m n : ℕ) :
    Prop :=
  ∃ (row : Fin n → Fin m) (s : Fin n → Γ) (P : Fin n → Set Z),
    IsSolution B row s P ∧ ∀ i, (P i).Nonempty ∧ good (P i)

/-- The least number of nonempty good pieces, `⊤` if there is no solution. -/
noncomputable def minPieces (Γ : Type*) [Group Γ] [MulAction Γ Z] (B : Set Z) (good : Set Z → Prop)
    (m : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasSolution Γ B good m n), (n : ℕ∞)

theorem minPieces_le {good : Set Z → Prop} {m n : ℕ} (h : HasSolution Γ B good m n) :
    minPieces Γ B good m ≤ n := iInf₂_le n h

theorem le_minPieces {good : Set Z → Prop} {m : ℕ} {a : ℕ∞}
    (h : ∀ n, HasSolution Γ B good m n → a ≤ n) : a ≤ minPieces Γ B good m := le_iInf₂ h

theorem exists_of_minPieces_eq {good : Set Z → Prop} {m n : ℕ} (h : minPieces Γ B good m = n) :
    HasSolution Γ B good m n := by
  classical
  by_cases hex : ∃ k, HasSolution Γ B good m k
  · have h1 : minPieces Γ B good m = (Nat.find hex : ℕ∞) :=
      le_antisymm (minPieces_le (Nat.find_spec hex))
        (le_minPieces fun k hk => by exact_mod_cast Nat.find_min' hex hk)
    have h2 : n = Nat.find hex := by exact_mod_cast h.symm.trans h1
    rw [h2]
    exact Nat.find_spec hex
  · exfalso
    have h1 : (⊤ : ℕ∞) ≤ minPieces Γ B good m := le_minPieces fun k hk => absurd ⟨k, hk⟩ hex
    rw [h] at h1
    exact ENat.coe_ne_top n (top_le_iff.1 h1)

/-- Empty pieces can be dropped, and any finite index set can be used. -/
theorem IsSolution.restrict (h : IsSolution B row s P) :
    IsSolution B (fun i : {i // (P i).Nonempty} => row i) (fun i => s i) (fun i => P i) where
  subset i := h.subset i
  disjoint x i i' hi hi' := Subtype.ext (h.disjoint x i i' hi hi')
  maps i := h.maps i
  target j y hy := by
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := h.target j y hy
    exact ⟨⟨i, _, h2⟩, ⟨h1, h2⟩, fun i' hi' => Subtype.ext (h3 i' hi')⟩
  cover x hx := by
    obtain ⟨i, hi⟩ := h.cover x hx
    exact ⟨⟨i, x, hi⟩, hi⟩

theorem IsSolution.reindex {ι' J' : Type*} (h : IsSolution B row s P) (e : ι' ≃ ι) (f : J ≃ J') :
    IsSolution B (fun i => f (row (e i))) (fun i => s (e i)) (fun i => P (e i)) where
  subset i := h.subset _
  disjoint x i i' hi hi' := e.injective (h.disjoint x _ _ hi hi')
  maps i := h.maps _
  target j y hy := by
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := h.target (f.symm j) y hy
    refine ⟨e.symm i, ⟨by simp [h1], by simpa using h2⟩, fun i' hi' => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact h3 _ ⟨by rw [Equiv.eq_symm_apply]; exact hi'.1, hi'.2⟩
  cover x hx := by
    obtain ⟨i, hi⟩ := h.cover x hx
    exact ⟨e.symm i, by simpa using hi⟩

theorem IsSolution.hasSolution [Finite ι] {m : ℕ} {row : ι → Fin m} (h : IsSolution B row s P)
    {good : Set Z → Prop} (hg : ∀ i, good (P i)) :
    HasSolution Γ B good m (Nat.card {i // (P i).Nonempty}) := by
  have e := (Finite.equivFin {i // (P i).Nonempty}).symm
  exact ⟨_, _, _, h.restrict.reindex e (Equiv.refl _), fun i => ⟨(e i).2, hg _⟩⟩

theorem IsSolution.minPieces_le [Finite ι] {m : ℕ} {row : ι → Fin m} (h : IsSolution B row s P)
    {good : Set Z → Prop} (hg : ∀ i, good (P i)) : minPieces Γ B good m ≤ Nat.card ι :=
  (Paper4.minPieces_le (h.hasSolution hg)).trans (by
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective)

/-- The number of pieces is the sum of the numbers in the rows. -/
theorem card_eq_sum_rows [Finite ι] [Fintype J] (row : ι → J) :
    Nat.card ι = ∑ j, Nat.card {i // row i = j} := by
  classical
  haveI := Fintype.ofFinite ι
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _

end Paper4
