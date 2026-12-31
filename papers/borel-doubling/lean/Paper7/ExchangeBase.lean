import Paper7.BinaryWordsBase
import Paper7.GreedyStages

/-!
# Paper 7, §15.3. Templates for simultaneous path exchanges

In one round every exchange uses the same old and new words. The
second source is the image of the first by a fixed group element.
A one-source shortening is represented by the same source twice.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame.Fine
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Fine.Choice

variable {n R : ℕ} {f : X n → X n} (s : Choice n R f)

/-- The exchange inequality for a general branching parameter and radius.
At n = 2 and R = 3 this agrees definitionally with Choice.Normal. -/
def NormalAt : Prop :=
  (∀ z a i b, (s.w z).val = a ++ i :: b → turn i (run b z) ≠ run b z) ∧
  ∀ z y a b c d i, (s.w z).val = a ++ i :: b → (s.w y).val = c ++ i :: d →
    turn i (run b z) = run d y → R < max (b.length + c.length) (a.length + d.length)

/-- No nonempty contiguous part returns to its initial rooted type. -/
def Loopless : Prop :=
  ∀ z a u b, (s.w z).val = a ++ (u ++ b) → u ≠ [] → run u (run b z) ≠ run b z

end Paper7.TreeGame.Fine.Choice

namespace Paper7.TreeGame.Exchange

variable {n R : ℕ}

abbrev W (n R : ℕ) := Word n R
abbrev Plan (n R : ℕ) := X n → W n R

/-- Count departures from a given rooted type with multiplicity. -/
def cost (v : X n) : List (Palette n) → X n → ℕ
  | [], _ => 0
  | _::w, z => (if run w z = v then 1 else 0) + cost v w z

theorem cost_append (v : X n) (u w : List (Palette n)) (z : X n) :
    cost v (u ++ w) z = cost v u (run w z) + cost v w z := by
  induction u with
  | nil => simp [cost]
  | cons i u ih => rw [List.cons_append,cost,cost,run_append,ih,add_assoc]

structure Template (n R : ℕ) where
  g : Γ n
  a : W n R
  b : W n R
  c : W n R
  d : W n R

instance : Countable (Template n R) := by
  let := Arrays.Example.countable n
  apply Injective.countable (f := fun t : Template n R => (t.g,t.a,t.b,t.c,t.d))
  ·
    rintro ⟨g,a,b,c,d⟩ ⟨g',a',b',c',d'⟩ e
    simpa using e

/-- An improvement depends on the current plan at just two sources.
The strict decrease is witnessed within R steps of either source. -/
structure Improves (s : Plan n R) (t : Template n R) (z : X n) : Prop where
  left : s z = t.a
  right : s (t.g • z) = t.b
  fixed : t.g • z = z → t.c = t.d
  first : run t.c.val z = run t.b.val (t.g • z)
  second : run t.d.val (t.g • z) = run t.a.val z
  drops : ∀ q : Γ n,
    cost (q • z) t.c.val z + cost (q • z) t.d.val (t.g • z) ≤
      cost (q • z) t.a.val z + cost (q • z) t.b.val (t.g • z)
  near : ∃ q ∈ products n R,
    cost (q • z) t.c.val z + cost (q • z) t.d.val (t.g • z) <
      cost (q • z) t.a.val z + cost (q • z) t.b.val (t.g • z)
  far : ∃ q ∈ products n R,
    cost (q • t.g • z) t.c.val z + cost (q • t.g • z) t.d.val (t.g • z) <
      cost (q • t.g • z) t.a.val z + cost (q • t.g • z) t.b.val (t.g • z)

end Paper7.TreeGame.Exchange
