import Paper7.RecurrentInterior

/-! # Paper 7 §§5.2 and 7.2. Completing the interior of a target

On a missing star select just one departure. The root at the new level
may also have any arrivals except the slot occupied by that departure.
Every prescribed landing has its full older target in the interior.
No internal edge involves a newly chosen star.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n i j : ℕ}

/-- All local tests on a finite interior. At a landing the entire
required target must be in the interior as well. -/
structure Interior (n : ℕ) (V : Finset Γ) (z : Raw) : Prop where
  sizes : ∀ v ∈ V, ∀ i, counts n i (z (v,i))
  valid : ∀ v ∈ V, ∀ i, fits (plan n i) (z (v,i))
  sep : ∀ v ∈ V, ∀ i a, a ∈ (z (v,i)).out → rev a ∉ (z (v,i)).inc
  linked : ∀ v ∈ V, ∀ a, v * edge a ∈ V →
    (a ∈ (z (v,level n a)).out ↔ a ∈ (z (v * edge a,level n a)).inc)
  landing : ∀ v ∈ V, ∀ i, 0 < i → (z (v,i)).inc.Nonempty → ∀ q ∈ (plan n i).patch,
    v * FreeGroup.mk q.1 ∈ V ∧
    z (v * FreeGroup.mk q.1,q.2) = (plan n i).witness (FreeGroup.mk q.1,q.2)

theorem target_root (n : ℕ) (pos : 0 < j) : (1 : Γ) ∈ vertices (plan n j).patch := by
  apply Site.vertex (i := 0)
  rw [patch_eq _ _ pos]
  exact ⟨[],fill_star (Finset.mem_insert_self _ _) pos,rfl⟩

theorem vertex_base {v : Γ} (h : v ∈ vertices (plan n j).patch) :
    Site (plan n j).patch v 0 := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  exact ⟨q.1,(complete n j).down q hq 0 (Nat.zero_le _),rfl⟩

def completeAt (x : Z n) (j : ℕ) (out : Γ → ℕ → Slot)
    (A : Finset Slot) (b : Γ → ℕ → Bool) : Raw := fun a =>
  if Site (plan n j).patch a.1 a.2 then x.val a
  else ⟨{out a.1 a.2},if a.1 = 1 ∧ a.2 = j then A else ∅,b a.1 a.2⟩

theorem prescribed (x : Z n) {v : Γ} (site : Site (plan n j).patch v i) (out A b) :
    completeAt x j out A b (v,i) = x.val (v,i) := ite_eq_left site

theorem higher (x : Z n) (v : Γ) (le : j ≤ i) (out A b) :
    completeAt x j out A b (v,i) =
      ⟨{out v i},if v = 1 ∧ i = j then A else ∅,b v i⟩ :=
  ite_eq_right fun h => (not_lt.mpr le) h.earlier

theorem complete_interior (x : Z n) (hit : (plan n j).target x.val 1)
    (out : Γ → ℕ → Slot) (validOut : ∀ v i, out v i ∈ (plan n i).slots)
    (A : Finset Slot) (validIn : A ⊆ (plan n j).slots) (avoid : rev (out 1 j) ∉ A)
    (b : Γ → ℕ → Bool) :
    Interior n (vertices (plan n j).patch) (completeAt x j out A b) := by
  have copied {v : Γ} {i : ℕ} (site : Site (plan n j).patch v i)
      {q} (h : q ∈ (plan n i).patch) :
      completeAt x j out A b (v * FreeGroup.mk q.1,q.2) = x.val (v * FreeGroup.mk q.1,q.2) :=
    prescribed _ (site.from_target (complete _ _) h) _ _ _
  constructor
  · intro v hv i
    by_cases hi : Site (plan n j).patch v i
    · rw [prescribed _ hi]
      exact (x.property i).sizes v
    have ne : i ≠ 0 := by rintro rfl; exact hi (vertex_base hv)
    simp only [completeAt,ite_eq_right hi,counts,ite_eq_right ne,Finset.card_singleton]
  · intro v _ i
    by_cases hi : Site (plan n j).patch v i
    · rw [prescribed _ hi]
      exact (x.property i).valid v
    simp only [completeAt,ite_eq_right hi,fits]
    refine ⟨Finset.singleton_subset_iff.mpr (validOut v i),?_⟩
    split
    · rename_i h
      rw [h.2]
      exact validIn
    · exact Finset.empty_subset _
  · intro v _ i a
    by_cases hi : Site (plan n j).patch v i
    · rw [prescribed _ hi]
      exact (x.property i).sep v a
    simp only [completeAt,ite_eq_right hi,Finset.mem_singleton]
    rintro rfl
    split
    · rename_i h
      rw [h.1,h.2]
      exact avoid
    · exact Finset.notMem_empty _
  · intro v hv a hw
    obtain ⟨h₁,h₂⟩ := internal (complete n j) v a hv hw
    rw [prescribed _ h₁,prescribed _ h₂]
    exact (x.property _).linked v a
  · intro v _ i pos inc q hq
    by_cases hi : Site (plan n j).patch v i
    · rw [prescribed _ hi] at inc
      exact ⟨(hi.from_target (complete n j) hq).vertex,
        (copied hi hq).trans ((x.property i).landing _ pos inc _ hq)⟩
    simp only [completeAt,ite_eq_right hi] at inc
    split at inc
    · rename_i h
      obtain ⟨rfl,hi'⟩ := h
      subst i
      have loc : Site (plan n j).patch (1 * FreeGroup.mk q.1) q.2 :=
        ⟨q.1,hq,(one_mul _).symm⟩
      exact ⟨loc.vertex,(prescribed _ loc _ _ _).trans (hit _ hq)⟩
    · simp at inc

/-- The actual target patch with arbitrary allowed choices of the new
root arrivals, and any selected departure at each missing star. -/
theorem many_arrivals (hn : 2 ≤ n) (pos : 0 < j)
    (out : Γ → ℕ → Slot) (validOut : ∀ v i, out v i ∈ (plan n i).slots)
    (A : Finset Slot) (validIn : A ⊆ (plan n j).slots) (avoid : rev (out 1 j) ∉ A) :
    ∃ z, Interior n (vertices (plan n j).patch) z ∧ (plan n j).target z 1 ∧
      ∀ v i, j ≤ i → (z (v,i)).out = {out v i} ∧
        (z (v,i)).inc = if v = 1 ∧ i = j then A else ∅ := by
  obtain ⟨x,hit⟩ := target_realized hn pos
  let b : Γ → ℕ → Bool := fun _ _ => false
  refine ⟨_,complete_interior x hit out validOut A validIn avoid b,?_,?_⟩
  · intro q hq
    have loc : Site (plan n j).patch (1 * FreeGroup.mk q.1) q.2 :=
      ⟨q.1,hq,(one_mul _).symm⟩
    exact (prescribed _ loc _ _ _).trans (hit _ hq)
  · intro v i hi
    rw [higher x v hi]
    exact ⟨rfl,rfl⟩

end Paper7.Recurrent
