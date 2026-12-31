import Mathlib.Topology.LocallyConstant.Basic
import Paper2.Precolor

/-! §6.2. Distance markings from finite projections. Color the finite
space first, respecting the prescribed values, and pull the colors back. -/

namespace Paper2.Marks

variable {X Y I : Type} [TopologicalSpace X] [Finite Y] [Countable I]
  {d : ℕ} {τ : I → X → X} {σ : I → Y → Y}

/-- A locally constant factor separating distinct vertices at distance at most
`j` yields a continuous distance marking extending any proper prescription
on a union of fibers that is constant on each fiber. -/
theorem finite_coloring (j : ℕ) (π : X → Y) (hc : IsLocallyConstant π)
    (hs : Function.Surjective π) (he : ∀ i x, π (τ i x) = σ i (π x))
    (hi : ∀ i, Function.Involutive (σ i))
    (hd : ∀ y, (near σ 1 y).Finite ∧ (near σ 1 y).ncard ≤ d)
    (hsep : ∀ x y, y ∈ near τ j x → π y ≠ π x)
    (B : Set Y) (l : Y → Palette d j)
    (hp : ∀ x y, y ∈ near τ j x → π x ∈ B → π y ∈ B → l (π x) ≠ l (π y)) :
    ∃ c : X → Palette d j, Continuous c ∧ (∀ x y, y ∈ near τ j x → c x ≠ c y) ∧
      ∀ x, π x ∈ B → c x = l (π x) := by
  have proj (w : List I) (x : X) : π (walk τ w x) = walk σ w (π x) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change π (τ i (walk τ w x)) = σ i (walk σ w (π x))
      rw [he,ih]
  have good (u v : Y) (h : v ∈ near σ j u) (hu : u ∈ B) (hv : v ∈ B) : l u ≠ l v := by
    obtain ⟨x,rfl⟩ := hs u
    obtain ⟨hne,w,hw,rfl⟩ := h
    rw [← proj] at hv ⊢
    have ne : walk τ w x ≠ x := fun e => hne ((proj w x).symm.trans (congrArg π e))
    exact hp _ _ ⟨ne,w,hw,rfl⟩ hu hv
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨g,_,hcol,hfix⟩ := greedy_with (fun i => measurable_of_countable (σ i)) hi j _
    (fun y => (degree_bound hi hd y j).1) (fun y => (degree_bound hi hd y j).2)
    B l (by trivial) (measurable_of_countable l) good
  refine ⟨g ∘ π,(hc.comp g).continuous,?_,fun x => hfix (π x)⟩
  intro x y h
  apply hcol (π x) (π y)
  obtain ⟨w,hw,rfl⟩ := h.2
  exact ⟨hsep _ _ h,w,hw,(proj w x).symm⟩

end Paper2.Marks
