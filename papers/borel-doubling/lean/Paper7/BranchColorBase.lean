import Paper7.BarrierSection

/-! # Paper 7, §13.2. Alternating palettes for a rooted branch -/

noncomputable section
open Paper7.Threshold

namespace Paper7.TreeGame.Garden

structure Coloring (n : ℕ) where
  paint : ℕ → Fin (2*n) → Palette n
  inj : ∀ d, Function.Injective (paint d)
  zero : ∀ d i, paint d i ≠ 0
  sep : ∀ d i j, paint d i ≠ paint (d+1) j
  starAt : ℕ → Palette n → Bool → Star n
  has : ∀ d c r, c ∉ Set.range (paint d) → (starAt d c r).has c
  role : ∀ d c r, c ∉ Set.range (paint d) → (starAt d c r).role c = r
  list : ∀ d c r, c ∉ Set.range (paint d) → ∀ i, (starAt d c r).has i ↔
    i = c ∨ i ∈ Set.range (paint d)

variable {n : ℕ}

def Coloring.walk (P : Coloring n) (x : X n) (d : ℕ) : List (Fin (2*n)) → X n
  | [] => x
  | i::w => P.walk (turn (P.paint d i) x) (d+1) w

def Coloring.Legal (P : Coloring n) (x : X n) (d : ℕ) (c : Palette n) :
    List (Fin (2*n)) → Prop
  | [] => ∃ r, star x = P.starAt d c r
  | i::w => (∃ r, star x = P.starAt d c r) ∧
      P.Legal (turn (P.paint d i) x) (d+1) (P.paint d i) w

end Paper7.TreeGame.Garden
