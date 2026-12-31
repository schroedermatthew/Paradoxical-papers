import Paper2.LayoutAux
import Paper2.LayoutMass
import Paper2.Twins

/-!
# §7.1. Initial graph, sites and simultaneous charges

Each old copy is marked by its terminal class and by the last block of
the deficit. The auxiliary summand is marked by the whole site name.
-/

noncomputable section
open Classical
namespace Paper2.Layout
open Rooted.Rows CompletionColors

variable {d t m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
  (n : Fin (d-1) → ℕ) (g : Fin t → ℕ)

local notation "W" => Sum.elim n g
local notation "L" => layered W hd hm
local notation "T" => terminal W hd hm

abbrev Base := (L).rules.Full × Graph.Stream
local notation "B" => Base hd hm n g
abbrev Space := B ⊕ B ⊕ Aux d g × Graph.Stream
local notation "S" => Space hd hm n g

theorem aux_left_clopen : IsClopen {x : Aux d g × Graph.Stream | x.1.left} :=
  (isClopen_discrete {a : Aux d g | a.left}).preimage continuous_fst

def baseGraph : Graph S (Color d) :=
  (L).graph.streams.twins (aux_left_clopen g)

def endCell (x : B) (hx : x.1 ∈ T) : Cell d g :=
  (⟨reserve W hd hm ((L).state x.1), fun h => (reserved W hd hm x.1 hx).1 (Fin.ext h)⟩,
    ⟨fun i => deficit W hd hm x.1 (.inr i), by
      intro i
      rw [deficit, ite_eq_left hx]
      exact entry_le_total ((L).state x.1).2.sum _ (.inr i)⟩)

def site : S → Site d g
  | .inl x => if hx : x.1 ∈ T then .end₀ (endCell hd hm n g x hx) else .old
  | .inr (.inl x) => if hx : x.1 ∈ T then .end₁ (endCell hd hm n g x hx) else .old
  | .inr (.inr y) => .aux y.1

theorem site₀ (x : B) (hx : x.1 ∈ T) :
    site hd hm n g (.inl x) = .end₀ (endCell hd hm n g x hx) := by
  rw [site, dite_eq_left hx]

theorem site₁ (x : B) (hx : x.1 ∈ T) :
    site hd hm n g (.inr (.inl x)) = .end₁ (endCell hd hm n g x hx) := by
  rw [site, dite_eq_left hx]

theorem site_old₀ (x : B) (hx : x.1 ∉ T) :
    site hd hm n g (.inl x) = .old := by
  rw [site, dite_eq_right hx]

theorem site_old₁ (x : B) (hx : x.1 ∉ T) :
    site hd hm n g (.inr (.inl x)) = .old := by
  rw [site, dite_eq_right hx]

local notation "R" => site hd hm n g

/-- A terminal has exactly one cell, specified by the reserved color and
the last block of the deficit. -/
theorem endCell_eq_iff (x : B) (hx : x.1 ∈ T) (e : Cell d g) :
    endCell hd hm n g x hx = e ↔ x.1 ∈ cell hd hm n g e.1.val e.2.val := by
  constructor
  · rintro rfl
    exact ⟨hx, rfl, rfl⟩
  · rintro ⟨_, h, h'⟩
    exact Prod.ext (Subtype.ext h) (Subtype.ext h')

theorem fiber_end₀ (e : Cell d g) :
    fiber R (.end₀ e) = Sum.inl '' (Prod.fst ⁻¹' cell hd hm n g e.1.val e.2.val) := by
  ext (x | x | y)
  · by_cases h : x.1 ∈ T
    · simp [fiber, site₀ hd hm n g x h, endCell_eq_iff]
    · simp [fiber, site_old₀ hd hm n g x h, cell, h]
  · by_cases h : x.1 ∈ T <;> simp [fiber, site, h]
  · simp [fiber, site]

private theorem image_iff {X Y : Type} {f : X → Y} {x : X} {u : Set X}
    (hf : Function.Injective f) : f x ∈ f '' u ↔ x ∈ u := by
  change x ∈ f ⁻¹' (f '' u) ↔ x ∈ u
  rw [Set.preimage_image_eq _ hf]

theorem fiber_end₁ (e : Cell d g) :
    fiber R (.end₁ e) = Sum.inr '' (Sum.inl '' (Prod.fst ⁻¹' cell hd hm n g e.1.val e.2.val)) := by
  ext (x | x | y)
  · by_cases h : x.1 ∈ T <;> simp [fiber, site, h]
  · rw [image_iff Sum.inr_injective, image_iff Sum.inl_injective]
    by_cases h : x.1 ∈ T
    · simp [fiber, site₁ hd hm n g x h, endCell_eq_iff]
    · simp [fiber, site_old₁ hd hm n g x h, cell, h]
  · simp [fiber, site]

theorem fiber_aux (a : Aux d g) :
    fiber R (.aux a) = Sum.inr '' (Sum.inr '' {x : Aux d g × Graph.Stream | x.1 = a}) := by
  ext (x | x | y)
  · by_cases h : x.1 ∈ T <;> simp [fiber, site, h]
  · by_cases h : x.1 ∈ T <;> simp [fiber, site, h]
  · rw [image_iff Sum.inr_injective, image_iff Sum.inr_injective]
    simp [fiber, site]

theorem site_lc : IsLocallyConstant R := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro s
  change IsOpen (fiber R s)
  cases s with
  | old =>
    have he : fiber R .old = Graph.sumSet (Prod.fst ⁻¹' Tᶜ)
        (Graph.sumSet (Prod.fst ⁻¹' Tᶜ) ∅) := by
      ext (x | x | y)
      · change R (.inl x) = Site.old ↔ x.1 ∉ T
        by_cases h : x.1 ∈ T <;> simp [site, h]
      · change R (.inr (.inl x)) = Site.old ↔ x.1 ∉ T
        by_cases h : x.1 ∈ T <;> simp [site, h]
      · change Site.aux y.1 = Site.old ↔ False
        simp
    rw [he]
    have hc : IsClopen (Prod.fst ⁻¹' Tᶜ : Set B) :=
      (terminal_clopen W hd hm).compl.preimage continuous_fst
    exact (Graph.sumSet_clopen hc (Graph.sumSet_clopen hc isClopen_empty)).2
  | end₀ e =>
    rw [fiber_end₀]
    exact isOpenMap_inl _ ((cell_clopen hd hm n g _ _).2.preimage continuous_fst)
  | end₁ e =>
    rw [fiber_end₁]
    exact isOpenMap_inr _ (isOpenMap_inl _ ((cell_clopen hd hm n g _ _).2.preimage continuous_fst))
  | aux a =>
    rw [fiber_aux]
    exact isOpenMap_inr _ (isOpenMap_inr _ ((isOpen_discrete {a}).preimage continuous_fst))

theorem site_hit (s : Site d g) (hs : s ≠ .old) : (fiber R s).Nonempty := by
  have ne (e : Cell d g) :
      (Prod.fst ⁻¹' cell hd hm n g e.1.val e.2.val : Set B).Nonempty := by
    obtain ⟨x, hx⟩ := cell_nonempty hd hm n g e.1.val
      (fun h => e.1.property (congrArg Fin.val h)) e.2.val e.2.property
    exact ⟨(x, fun _ => false), hx⟩
  cases s with
  | old => exact (hs rfl).elim
  | end₀ e =>
    rw [fiber_end₀]
    exact (ne e).image _
  | end₁ e =>
    rw [fiber_end₁]
    exact ((ne e).image _).image _
  | aux a => exact ⟨.inr (.inr (a, fun _ => false)), rfl⟩

theorem site_side (x : S) (hx : R x ≠ .old) :
    x ∈ (baseGraph hd hm n g).left ↔ (R x).left := by
  rcases x with x | x | y
  · by_cases h : x.1 ∈ T
    · rw [site₀ hd hm n g x h]
      exact iff_of_true (terminal_right W hd hm h) trivial
    · exact (hx (site_old₀ hd hm n g x h)).elim
  · by_cases h : x.1 ∈ T
    · rw [site₁ hd hm n g x h]
      exact iff_of_false (terminal_right W hd hm h) id
    · exact (hx (site_old₁ hd hm n g x h)).elim
  · exact Iff.rfl

theorem site_stop (x : S) (a : Aux d g) (hx : R x = .aux a) (i : Color d) :
    x ∉ (baseGraph hd hm n g).active i := by
  rcases x with x | x | y
  · by_cases h : x.1 ∈ T <;> simp [site, h] at hx
  · by_cases h : x.1 ∈ T <;> simp [site, h] at hx
  · exact id

/-- The entire old forest and the auxiliary vertex space with all the
charge values needed to attach the remaining maps. -/
theorem seed (hd' : 3 ≤ d) : ∃ μ, Seed (baseGraph hd hm n g) R μ := by
  obtain ⟨a₀, h₀, f₀, d₀, m₀⟩ := old_charges hd hm n g hd' true
  obtain ⟨a₁, h₁, f₁, d₁, m₁⟩ := old_charges hd hm n g hd' false
  obtain ⟨a₂, h₂, f₂, d₂, m₂⟩ := auxiliary hd' g
  refine ⟨Graph.twinCharge a₀ a₁ a₂,
    (L).graph.streams.twins_acyclic _ ((L).graph.streams_acyclic (L).acyclic),
    site_lc hd hm n g, site_stop hd hm n g, site_side hd hm n g, site_hit hd hm n g,
    (L).graph.streams.twins_fills h₀ h₁ h₂ f₀ f₁ f₂,
    (L).graph.streams.twins_invariant _ h₀ h₁ h₂, ?_, ?_, mass_sum hd'⟩
  · intro k
    rw [baseGraph, Graph.twinCharge_difference, d₀, d₁, d₂]
    simp
  · intro k s hs
    cases s with
    | old => exact (hs rfl).elim
    | end₀ e =>
      rw [fiber_end₀, (L).graph.streams.twinCharge_first h₀ h₁ h₂, m₀]
      simp [Site.mass, Aux.mass]
    | end₁ e =>
      rw [fiber_end₁, (L).graph.streams.twinCharge_second h₀ h₁ h₂, m₁]
      simp [Site.mass]
    | aux a =>
      rw [fiber_aux, (L).graph.streams.twinCharge_ambient h₀ h₁ h₂, m₂]
      rfl

end Paper2.Layout
