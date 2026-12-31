import Paper2.RootedCover
import Paper2.Obstruction

/-! §6.2. The finite quotients used to mark the lifts of paired slots.
The coordinate of index j separates all reduced words through length j. -/
noncomputable section
namespace Paper2.Rooted
open Marks

structure Motion (n : ℕ) where
  X : Type
  [topology : TopologicalSpace X]
  ρ : Fin n → X ≃ₜ X
  invol : ∀ i, Function.Involutive (ρ i)
  Y : ℕ → Type
  [finite : ∀ j, Finite (Y j)]
  cut : ∀ j, X → Y j
  lc : ∀ j, IsLocallyConstant (cut j)
  onto : ∀ j, Function.Surjective (cut j)
  gen : ∀ j, Fin n → Y j → Y j
  factor : ∀ j i x, cut j (ρ i x) = gen j i (cut j x)
  sep : ∀ j (w : List (Fin n)), w ≠ [] → w.length ≤ j → w.IsChain (· ≠ ·) →
    ∀ x, cut j (walk (fun i => ρ i) w x) ≠ cut j x
  mass : Set X → ℚ
  split : ClopenCharge mass
  total : mass Set.univ = 1
  empty : mass ∅ = 0
  nonneg : ∀ U, 0 ≤ mass U
  inv : ∀ i U, IsClopen U → mass (ρ i ⁻¹' U) = mass U

attribute [instance] Motion.topology Motion.finite

theorem Motion.free {n : ℕ} (F : Motion n) (w : List (Fin n)) (hn : w ≠ [])
    (hc : w.IsChain (· ≠ ·)) (x : F.X) : walk (fun i => F.ρ i) w x ≠ x :=
  fun h => F.sep w.length w hn le_rfl hc x (congrArg (F.cut _) h)

end Paper2.Rooted
