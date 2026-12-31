import Paper2.Graph
import Paper2.Cone

/-!
# Reading the matchings from the blocks in Section 10

The input here is the incidence data of Sections 10.4–10.6 on an actual colored
graph. Every count k in the first band uses the first k blocks, including
the last block when k = d. In §10.6 only the first three blocks are needed,
so the changed last slot is outside this band.
-/

noncomputable section

namespace Paper2

open Classical

variable {V I : Type*} [TopologicalSpace V] [Fintype I] {G : Graph V I} {t k d : ℕ}

/-- The contribution of a block of colors at a vertex. The distinguished extra
sheet has no piece number. Both Aⱼ and Bⱼ have piece number j, starting at 0. -/
def blockDegree (t j : ℕ) : Option ℕ → ℕ
  | none => 1
  | some r => if r = j then t else 0

/-- Local data on the given graph. Each block is a set of colors. The incident
counts specify the number of slots it uses, independent of any proposed load. -/
structure BlockData (G : Graph V I) (t d : ℕ) where
  piece : V → Option ℕ
  locally : IsLocallyConstant piece
  identity : I
  present : ∀ x, x ∈ G.active identity ↔ piece x ≠ none
  paired : ∀ x, x ∈ G.active identity → piece (G.turn identity x) = piece x
  colors : ℕ → Set I
  slots : ∀ j < min (2 * t - 1) d, ∀ x,
    (∑ i, if i ∈ colors j then G.unitLoad x i else 0) = blockDegree t j (piece x)

namespace BlockData

variable (B : BlockData G t d)

/-- The amount assigned to the identity edge when k blocks are turned on. -/
def deficit (t k : ℕ) : Option ℕ → ℕ
  | none => 0
  | some r => if r < k then k - t else k

theorem sum_deficit (hk : t ≤ k) (p : Option ℕ) :
    (∑ j ∈ Finset.range k, blockDegree t j p) + deficit t k p = k := by
  cases p with
  | none => simp [blockDegree, deficit]
  | some r =>
    simp [blockDegree, deficit]
    split <;> omega

/-- Give one unit to each color in the first k blocks, then fill the remaining
demand along the identity. In particular the indices of colors are never used
to choose a discontinuous order at a vertex. -/
def load (k : ℕ) (x : V) (i : I) : ℕ :=
  (∑ j ∈ Finset.range k, if i ∈ B.colors j then G.unitLoad x i else 0) +
    if i = B.identity then deficit t k (B.piece x) else 0

theorem valid (k : ℕ) : G.Valid (B.load k) := by
  constructor
  · intro x i h
    have hz := G.valid_unit.off x i h
    by_cases hi : i = B.identity
    · subst i
      have hn : B.piece x = none := by
        by_contra hn
        exact h ((B.present x).mpr hn)
      simp [load, hz, hn, deficit]
    · simp [load, hz, hi]
  · intro x i h
    have he := G.valid_unit.symm x i h
    by_cases hi : i = B.identity
    · subst i
      simp [load, he, B.paired _ h]
    · simp [load, hi, he]

theorem locallyConstant (k : ℕ) : IsLocallyConstant (B.load k) := by
  exact (G.lc_unit.prodMk B.locally).comp fun p i =>
    (∑ j ∈ Finset.range k, if i ∈ B.colors j then p.1 i else 0) +
      if i = B.identity then deficit t k p.2 else 0

theorem perfect (hk : t ≤ k) (hu : k ≤ 2 * t - 1) (hkd : k ≤ d) :
    G.Perfect (B.load k) k := by
  refine ⟨B.valid k, fun x => ?_⟩
  unfold load
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have he := Finset.sum_congr (s₁ := Finset.range k) rfl
    (fun j hj => B.slots j (lt_of_lt_of_le (Finset.mem_range.mp hj)
      (le_min hu hkd)) x)
  rw [he]
  simpa using sum_deficit hk (B.piece x)

include B in
/-- §10.5. Use the first k blocks and fill the deficits along the identity. -/
theorem band (hd : 2 * t - 1 ≤ d) (hk : t ≤ k) (hu : k ≤ 2 * t - 1) :
    k ∈ G.clopenSpectrum :=
  ⟨B.load k, B.perfect hk hu (hu.trans hd), B.locallyConstant k⟩

include B in
/-- All large counts, by repeatedly subtracting t until the first band is reached. -/
theorem tail (hd : 2 * t - 1 ≤ d) (ht : 2 ≤ t) (hk : t ≤ k) :
    k ∈ G.clopenSpectrum := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 2 * t - 1
    · exact B.band hd hk h
    have ht' := B.band hd le_rfl (by omega)
    have hr := ih (k - t) (by omega) (by omega)
    simpa [Nat.sub_add_cancel hk] using G.clopenSpectrum.add_mem hr ht'

include B in
/-- The spectrum conclusion of Theorem 6, reduced to the graph incidence data
and conservation of the embedded value u by the designated word counts. -/
theorem spectra [NeZero d] {Q : Type*} [AddCommMonoid Q]
    (hd : 2 * t - 1 ≤ d)
    (ht : 2 ≤ t) (ι : BoxCone t d →+ Q) (hi : Function.Injective ι)
    {W : Set ℕ} (hw : (G.clopenSpectrum : Set ℕ) ⊆ W)
    (hvalue : ∀ k ∈ W, k • ι (BoxCone.total t d) = (2 * k) • ι (BoxCone.total t d)) :
    (G.clopenSpectrum : Set ℕ) = {k | k = 0 ∨ t ≤ k} ∧ W = {k | k = 0 ∨ t ≤ k} := by
  have h₁ : W ⊆ {k | k = 0 ∨ t ≤ k} := by
    intro k hk
    apply (BoxCone.threshold (t := t) (d := d) k).mp
    apply hi
    simp only [map_nsmul]
    exact hvalue k hk
  have h₂ : {k | k = 0 ∨ t ≤ k} ⊆ (G.clopenSpectrum : Set ℕ) := by
    rintro k (rfl | hk)
    · exact G.clopenSpectrum.zero_mem
    · exact B.tail hd ht hk
  exact ⟨Set.Subset.antisymm (hw.trans h₁) h₂, Set.Subset.antisymm h₁ (h₂.trans hw)⟩

end BlockData

end Paper2
