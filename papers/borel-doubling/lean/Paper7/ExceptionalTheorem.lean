import Paper7.ExceptionalBridge
import Paper7.ComeagerGraph
import Paper7.PatchTheorem

/-! # Paper 7 §13.3. Reduction of Proposition 4 to the matching input

The remaining hypothesis in the two concrete implications is a partial
Borel matching on an invariant residual subspace. The radius uses the
words of TreeGame.Within, also on the complement.
-/

noncomputable section
open Set Function Classical Paper7.TreeGame Paper7.Threshold
open Paper7.Arrays.Example (Γ T)
open Paper7.Comeager (action SingleMoves)

namespace Paper7.Exceptional

/-- A measurable partial matching on two copies versus one, allowing
meagre exceptions in all three copies of an invariant residual Gδ. -/
def Matching (n : ℕ) (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y]
    [MulAction (Γ n) Y] : Prop :=
  ∃ Z : Set Y, IsGδ Z ∧ IsMeagre Zᶜ ∧
    (∀ g : Γ n, ∀ x : Y, x ∈ Z → g • x ∈ Z) ∧
    ∃ R : Bool → Set (Z × Z), (∀ b, MeasurableSet (R b)) ∧
      (∀ b x y, (x,y) ∈ R b → ∃ i : Palette n, generator i • x.val = y.val) ∧
      (∀ b x y z, (x,y) ∈ R b → (x,z) ∈ R b → y = z) ∧
      (∀ b c x z y, (x,y) ∈ R b → (z,y) ∈ R c → b = c ∧ x = z) ∧
      (∀ b, IsMeagre {x | ¬∃ y, (x,y) ∈ R b}) ∧
      IsMeagre {y | ¬∃ b x, (x,y) ∈ R b}

def Proposition4 (n : ℕ) (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y]
    [MulAction (Γ n) Y] : Prop :=
  ∃ (C : Set Y) (inv : ∀ g : Γ n, ∀ x : Y, x ∈ C → g • x ∈ C),
    IsGδ C ∧ IsMeagre Cᶜ ∧ SingleMoves (generator (n := n)) C inv ∧
      Dense Cᶜ ∧ ClosedUnion Cᶜ ∧
      (letI := action Cᶜ (complement_inv inv)
       ∀ r, 1 ≤ r → ((∃ f : Y → Y, Within n r f) ↔
         ∃ f : ↥Cᶜ → ↥Cᶜ, Within n r f))

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [MulAction (Γ n) Y] [ContinuousConstSMul (Γ n) Y]

theorem from_doubling (all : DenseImages (Γ n) Y)
    {C : Set Y} (inv : ∀ g : Γ n, ∀ x : Y, x ∈ C → g • x ∈ C)
    (gd : IsGδ C) (small : IsMeagre Cᶜ)
    (single : SingleMoves (generator (n := n)) C inv) : Proposition4 n Y := by
  obtain ⟨hd,hf,eq⟩ := from_single all inv gd small single
  exact ⟨C,inv,gd,small,single,hd,hf,eq⟩

theorem from_matching [BaireSpace Y] (all : DenseImages (Γ n) Y)
    (matchData : Matching n Y) : Proposition4 n Y := by
  let := Arrays.Example.countable n
  obtain ⟨Z,hz,hm,inv,R,hr,step,left,right,hp,hq⟩ := matchData
  obtain ⟨C,hc,gd,small,single⟩ := Comeager.graphical_doubling
    (generator (n := n)) Z hz hm inv R hr step left right hp hq
  exact from_doubling all hc gd small single

theorem rooted (hn : 2 ≤ n) (matchData : Matching n (X n)) : Proposition4 n (X n) := by
  exact from_matching (dense_image_of_moves hn) matchData

theorem arrays (hn : 2 ≤ n) (matchData : Matching n (T n)) : Proposition4 n (T n) := by
  let := Arrays.Example.countable n
  exact from_matching (Patch.array_dense_image hn) matchData

end Paper7.Exceptional
