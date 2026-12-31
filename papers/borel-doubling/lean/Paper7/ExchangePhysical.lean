import Paper7.ExchangeLimit
import Paper7.Geodesic

/-! # Paper 7 §15.3. The exchange inequality at a physical crossing

Loop erasure leaves live, nonbacktracking paths in every realization.
Project an opposed pair of traversals to its rooted descriptions to read
the same four lengths in the limiting inequality.
-/

noncomputable section
open Set Function Classical Paper7.Threshold Paper2.Rooted Paper2.Marks
namespace Paper7.TreeGame.Fine.Choice
open Geodesic

variable {n R : ℕ} {f : X n → X n} {s : Choice n R f}

private theorem path_of_no_loop (z : X n) (w : List (Palette n))
    (h : ∀ a u b, w = a ++ (u ++ b) → u ≠ [] → run u (run b z) ≠ run b z) :
    Path turn z w := by
  induction w with
  | nil => exact ⟨trivial,List.isChain_nil⟩
  | cons i w ih =>
    have tail := ih fun a u b e => h (i :: a) u b (by rw [e];rfl)
    have move := h [] [i] w rfl (by simp)
    rw [run_cons,run_nil] at move
    refine ⟨⟨tail.1,?_⟩,List.isChain_cons.mpr ⟨?_,tail.2⟩⟩
    · rwa [← smul_word]
    · intro j hj e
      subst j
      cases w with
      | nil => simp at hj
      | cons k w =>
        obtain rfl : k = i := Option.some.inj hj
        exact h [] [k,k] w rfl (by simp) (by rw [run_cons,run_cons,run_nil,invol])

theorem Loopless.path (h : s.Loopless) (z : X n) : Path turn z (s.w z).val :=
  path_of_no_loop z _ (h z)

theorem Loopless.route {V : Type} (h : s.Loopless) (L : Lift n V) (v : V) :
    s.route L v = (s.w (L.atRoot v)).val :=
  record_of_path (h.path _)

theorem NormalAt.physical {V : Type} (h : s.NormalAt) (loops : s.Loopless)
    (L : Lift n V) (v u : V) (a b c d : List (Palette n)) (i : Palette n)
    (first : s.route L v = a ++ i :: b) (second : s.route L u = c ++ i :: d)
    (opposed : L.next i (walk L.next b v) = walk L.next d u) :
    R < max (b.length + c.length) (a.length + d.length) := by
  rw [loops.route] at first second
  apply h.2 _ _ _ _ _ _ _ first second
  have e := congrArg L.atRoot opposed
  rw [L.acts,map_walk L.acts,map_walk L.acts,← smul_word,← smul_word] at e
  exact e

end Paper7.TreeGame.Fine.Choice
