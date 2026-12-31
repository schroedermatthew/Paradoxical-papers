import Paper7.BandWeights
import Paper7.BandInterval

/-! # Paper 7, §12.2. A shared interval coordinate on each internal link -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle
namespace Paper7.TreeGame.Port
variable {n : ℕ}

def key (x : Ω n) := x.val.1
def word (x : Ω n) := (key x).1
def off (x : Ω n) := (key x).2
def time (x : Ω n) := x.val.2

namespace Templates
variable (P : Templates n)

def label (x : Ω n) := P.s (word x) (off x)

def Link (c : Palette n) (x y : Ω n) : Prop :=
  ∃ (b : Bool) (j k : ℕ), word y = b :: word x ∧ j < m n b ∧ k < up n (word y) ∧
    c = (P.input b j (off x)).succ ∧ c = (P.output k (off y)).succ ∧
    time x + j * W n (word x) = time y + k * W n (word y)

end Templates
end Paper7.TreeGame.Port
