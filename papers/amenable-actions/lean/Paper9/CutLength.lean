import Paper9.CutCompose

/-! §3.1. Symmetric word bounds for the motions. Concatenate
words by adding their budgets, allowing unused letters. -/
open Set
namespace Paper9.Cut

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    {S : Set G} {n m : ℕ} {g h : G}

inductive Words (S : Set G) : ℕ → G → Prop
  | one (n : ℕ) : Words S n 1
  | letter {g : G} : g ∈ S → Words S 1 g
  | inv {n : ℕ} {g : G} : Words S n g → Words S n g⁻¹
  | mul {n m : ℕ} {g h : G} : Words S n g → Words S m h → Words S (n+m) (g*h)
  | mono {n : ℕ} {g : G} {m : ℕ} : Words S n g → n ≤ m → Words S m g

def Short (G : Type) [Group G] [MulAction G X] (S : Set G) (L : ℕ)
    (A B : Set X) (m n : ℕ) :=
  ∃ p : Packing G A B (Fin m) (Fin n), ∀ i x, Words S L (p.step i x).1

end Paper9.Cut
