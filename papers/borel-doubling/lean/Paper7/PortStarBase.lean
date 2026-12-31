import Paper7.BarrierTheorem

/-! # Paper 7, §12.2. Colored star templates for the interior law

Every allowed position reads its nonzero color by permuting the offset.
This permits a uniform choice of offset conditioned on a specified slot.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold
namespace Paper7.TreeGame.Port

abbrev Offset (n : ℕ) := Fin (4*n)

def m (n : ℕ) (b : Bool) := if b then n-1 else 1

def up (n : ℕ) (w : List Bool) :=
  if w = [] then 0 else if heightLabel w = 0 then n else n+1

structure Templates (n : ℕ) where
  s : List Bool → Offset n → Star n
  input : Bool → ℕ → Equiv.Perm (Offset n)
  output : ℕ → Equiv.Perm (Offset n)
  inc : ∀ w o i, i ∈ (s w o).inc ↔ ∃ b j, j < m n b ∧ i = (input b j o).succ
  out : ∀ w o (j : ℕ), j < up n w → (output j o).succ ∈ (s w o).out
  oneIn : ∀ o b j b' j', j < m n b → j' < m n b' →
    input b j o = input b' j' o → b = b' ∧ j = j'
  oneOut : ∀ o j j', j < n+1 → j' < n+1 → output j o = output j' o → j = j'
  full : ∀ w o, 0 < heightLabel w → ∀ i ∈ (s w o).out,
    ∃ j, j < up n w ∧ i = (output j o).succ
  reserve : ∀ w o, heightLabel w = 0 → (0 : Palette n) ∈ (s w o).out
  parent : X n → X n
  cont : Continuous parent
  moves : ∀ x, ∃ i, turn i x = parent x
  read : ∀ w o x, w ≠ [] → star x = s w o →
    ∃ j, j < up n w ∧ turn (output j o).succ x = parent x

end Paper7.TreeGame.Port
