import Paper7.BarrierWeights
import Paper7.BranchPlayBase

/-! # Paper 7, §13.2. Expanding prefix codes into disjoint families of leaves

In one interval of radii fix the d initial symbols from the Kraft code
and let the final l−d symbols vary freely. No requested leaf lies strictly
below another, even when distinct radii use different depths. -/

open Paper7.Growth Function Set
namespace Paper7.TreeGame.Garden

variable {q : ℕ}

def expand (d : ℕ) (w : ℕ → Fin q) {k : ℕ} (v : Fin k → Fin q) :=
  List.ofFn (fun i : Fin d => w i.val) ++ List.ofFn v

theorem expand_size (d : ℕ) (w : ℕ → Fin q) {k : ℕ} (v : Fin k → Fin q) :
    (expand d w v).length = d+k := by simp [expand]

theorem expand_entry {d k : ℕ} (w : ℕ → Fin q) (v : Fin k → Fin q) {i : ℕ} (hi : i < d) :
    (expand d w v)[i]'(by rw [expand_size]; omega) = w i := by
  unfold expand
  rw [List.getElem_append_left (by simpa using hi),List.getElem_ofFn]

theorem expand_inj (d : ℕ) (w : ℕ → Fin q) (k : ℕ) :
    Injective (fun v : Fin k → Fin q => expand d w v) :=
  fun _ _ h => List.ofFn_injective (List.append_cancel_left h)

def leaves (s : Finset ℕ) (d l : ℕ → ℕ) (w : ℕ → ℕ → Fin q) : Set (List (Fin q)) :=
  {u | ∃ r ∈ s, d r ≤ l r ∧ ∃ v : Fin (l r - d r) → Fin q, u = expand (d r) (w r) v}

theorem incomparable {s : Finset ℕ} {d : ℕ → ℕ} {w : ℕ → ℕ → Fin q}
    (code : PrefixCode s d w) (l : ℕ → ℕ) : Leaves (leaves s d l w) := by
  rintro _ ⟨r,hr,_,u,rfl⟩ _ ⟨t,ht,_,v,rfl⟩ pre
  by_cases h : r = t
  · subst t
    exact pre.eq_of_length (by rw [expand_size,expand_size])
  obtain ⟨i,ir,it,diff⟩ := code r hr t ht h
  have eq := pre.getElem (i := i) (by rw [expand_size]; omega)
  exact (diff (((expand_entry _ _ ir).symm.trans eq).trans (expand_entry _ _ it))).elim

theorem bounded {s : Finset ℕ} {d l : ℕ → ℕ} {w : ℕ → ℕ → Fin q} :
    ∀ u ∈ leaves s d l w, u.length ≤ s.sup l := by
  rintro _ ⟨r,hr,fit,v,rfl⟩
  rw [expand_size,Nat.add_sub_of_le fit]
  exact Finset.le_sup hr

end Paper7.TreeGame.Garden
