import Paper7.Games
import Paper7.RecurrentBoundary
import Paper7.RecurrentFlowBounds

/-! # Paper 7 §6. A signed game and its patch bounds -/

noncomputable section
open Set Function Classical Paper2.EdgeGame
namespace Paper7.Recurrent.Game

variable {n k : ℕ}

structure Values (P : FreeScores n k) where
  β : Slot → ℤ → ℤ
  blank : Slot → ℤ → ℤ
  anti : ∀ a q, blank a q + blank (rev a) q ≤ 0
  off : ∀ a ∉ P.support, ∀ q, β a q = 0 ∧ blank a q = 0
  low : ∀ a q, q < -(P.R : ℤ) → β a q = 0 ∧ blank a q = 0
  high : ∀ a q, (P.R : ℤ) ≤ q → β a q = β a P.R ∧ blank a q = blank a P.R
  finish : ∀ {V : Finset Γ} {z : Raw}, Connected V → Interior n V z → ∀ t : Γ → ℤ,
    ∃ x : Z n, x ∈ freePart n ∧ (∀ v ∈ V, ∀ i, x.val (v,i) = z (v,i)) ∧
      ∀ v ∈ V, ∀ a, v * edge a ∉ V →
        P.F a (t v - delta x v a) (v⁻¹ • x) ≤
          (if a ∈ (z (v,level n a)).out then β a (t v - (plan n (level n a)).height)
           else if rev a ∈ (z (v,level n a)).inc then -β (rev a) (t v)
           else blank a (t v))

def Local (n : ℕ) (z : Raw) (v : Γ) (i : ℕ) : Prop :=
  counts n i (z (v,i)) ∧ fits (plan n i) (z (v,i)) ∧
  (∀ a ∈ (z (v,i)).out, rev a ∉ (z (v,i)).inc) ∧
  (0 < i → (z (v,i)).inc.Nonempty → (plan n i).target z v)

def Link (n : ℕ) (z : Raw) (v : Γ) (a : Slot) : Prop :=
  a ∈ (z (v,level n a)).out ↔ a ∈ (z (v * edge a,level n a)).inc

def Status (n : ℕ) (a : Slot) (p q : Prop) (z : Raw) : Prop :=
  (a ∈ (z (1,level n a)).out ↔ p) ∧ (rev a ∈ (z (1,level n a)).inc ↔ q)

/-- All tests charged to this half through round t. At the cut the agreed
status is checked separately at each endpoint. For an internal edge the
later of the two announcements is the time of the agreement check. -/
structure Good (n : ℕ) (a : Slot) (p q : Prop) (z : Raw) (t : ℕ) : Prop where
  status : reveal n 1 (level n a) ≤ t → Status n a p q z
  stars : ∀ v, Away a v → ∀ i, reveal n v i ≤ t → Local n z v i
  edges : ∀ v, Away a v → ∀ b, Away a (v * edge b) →
    reveal n v (level n b) ≤ t → reveal n (v * edge b) (level n b) ≤ t → Link n z v b

end Paper7.Recurrent.Game
