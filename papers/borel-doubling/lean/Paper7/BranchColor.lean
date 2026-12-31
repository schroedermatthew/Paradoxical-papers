import Paper7.BranchColorPaint
import Paper7.BranchColorDecode

/-! # Paper 7, §13.2. Ordered alternating branches and terminal counts -/

open Paper7.Threshold Function Set

namespace Paper7.TreeGame.Garden

variable {n : ℕ}

/-- This witness uses consecutive palettes, and the incoming child edges
are precisely the first n or n−1 in color order. -/
theorem coloring_ordered (hn : 2 ≤ n) :
    ∃ P : Coloring n, P.paint = ink n ∧
      ∀ d c r, c ∉ range (P.paint d) →
        ∀ i, P.paint d i ∈ (P.starAt d c r).inc ↔ i.val < (if r then n-1 else n) := by
  choose t h using star_exists hn
  let P : Coloring n :=
    { paint := ink n
      inj := fun d => (ink_strict d).injective
      zero := ink_ne_zero
      sep := ink_sep
      starAt := t
      has := fun d c r hc => (h d c r hc).1
      role := fun d c r hc => (h d c r hc).2.1
      list := fun d c r hc => (h d c r hc).2.2.1 }
  exact ⟨P,rfl,fun d c r hc => (h d c r hc).2.2.2⟩

theorem coloring (hn : 2 ≤ n) : Nonempty (Coloring n) := by
  obtain ⟨P,_⟩ := coloring_ordered hn
  exact ⟨P⟩

namespace Coloring

variable (P : Coloring n)

/-- Equal-depth specified vertices in one piece have distinct rooted types. -/
theorem distinct (x : X n) {u v : List (Fin (2*n))}
    (a : P.Legal x 0 0 u) (b : P.Legal x 0 0 v) (e : u.length = v.length)
    (eq : P.walk x 0 u = P.walk x 0 v) : u = v :=
  (P.decode a b e eq).2

/-- The lists of child indices represent actual words of exactly the
same length in the original alphabet. -/
theorem terminal_word (x : X n) (d : ℕ) (u : List (Fin (2*n))) :
    ∃ w : List (Palette n), w.length = u.length ∧ w.foldr turn x = P.walk x d u := by
  induction u generalizing x d with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i u ih =>
    obtain ⟨w,hl,hw⟩ := ih (turn (P.paint d i) x) (d+1)
    exact ⟨w ++ [P.paint d i],by simp [hl],by simp [hw,walk]⟩

/-- Counting distinct terminal types needs only equal depth and legality.
In particular it is insensitive to coincidences of rooted types elsewhere. -/
theorem terminal_count (x : X n) (A : Finset (List (Fin (2*n)))) (l : ℕ)
    (leg : ∀ u ∈ A, P.Legal x 0 0 u) (len : ∀ u ∈ A, u.length = l) :
    ∃ B : Finset (X n), B.card = A.card ∧
      (∀ z ∈ B, ∃ u ∈ A, P.walk x 0 u = z) ∧
      ∀ z ∈ B, ∃ w : List (Palette n), w.length = l ∧ w.foldr turn x = z := by
  classical
  refine ⟨A.image (P.walk x 0),Finset.card_image_iff.mpr ?_,?_,?_⟩
  · intro u hu v hv e
    exact P.distinct x (leg u hu) (leg v hv) ((len u hu).trans (len v hv).symm) e
  · exact fun _ hz => Finset.mem_image.mp hz
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w,hw,e⟩ := P.terminal_word x 0 u
    exact ⟨w,hw.trans (len u hu),e⟩

end Coloring
end Paper7.TreeGame.Garden
