import Paper2.Threshold

/-!
# Paper 2, §10.6. Prescribing which side is properly infinite

Each color already acts by an involution. Reversing the choice of left side
therefore reverses each clopen color restriction and keeps the underlying
simple graph. Every route is still available, with the same endpoint stacks.
-/

noncomputable section
open Classical

namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] (G : Graph V I)

/-- Interchange the two clopen sides of the presentation. -/
def swapSides : Graph V I where
  left := G.leftᶜ
  left_clopen := G.left_clopen.compl
  active := G.active
  clopen := G.clopen
  turn := G.turn
  invol := G.invol
  stays := G.stays
  changes := fun i x hx => not_congr (G.changes i x hx)
  unique := G.unique

@[simp] theorem swapSides_left : G.swapSides.left = G.leftᶜ := rfl

@[simp] theorem swapSides_invol : G.swapSides.swapSides = G := by
  simp [swapSides]

@[simp] theorem swapSides_graph : G.swapSides.graph = G.graph := rfl

@[simp] theorem swapSides_minimal : G.swapSides.Minimal ↔ G.Minimal := Iff.rfl

theorem swapSides_pair {r : Set V × Set V} (hr : r ∈ G.pairs) :
    r.swap ∈ G.swapSides.pairs := by
  have hB := (G.pairs_clopen r hr).2
  obtain ⟨i, _, hs, he⟩ := hr
  refine ⟨i, hB, ?_, ?_⟩
  · change r.2 ⊆ G.active i ∩ G.leftᶜ
    rw [he]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨G.stays _ _ (hs hx).1, fun h => (G.changes _ _ (hs hx).1).mp h (hs hx).2⟩
  · change r.1 = G.turn i '' r.2
    rw [he, ← Set.image_comp]
    have hf : G.turn i ∘ G.turn i = id := funext (G.invol i)
    rw [hf, Set.image_id]

private theorem prob_of_swapSides (h : HasInvariantProb G.swapSides.pairs) :
    HasInvariantProb G.pairs := by
  obtain ⟨μ, hμ, he⟩ := h
  exact ⟨μ, hμ, fun _ hr => (he _ (G.swapSides_pair hr)).symm⟩

@[simp] theorem swapSides_probability : HasInvariantProb G.swapSides.pairs ↔
    HasInvariantProb G.pairs :=
  ⟨G.prob_of_swapSides, by simpa using G.swapSides.prob_of_swapSides⟩

variable {G} {α : Type*} [Zero α] {w : V → I → α}

theorem Valid.swapSides (h : G.Valid w) : G.swapSides.Valid w := ⟨h.off, h.symm⟩

variable [Fintype I] {p q : V → ℕ}

theorem Perfect.swapSides {u : V → I → ℕ} {k : ℕ} (h : G.Perfect u k) :
    G.swapSides.Perfect u k := ⟨h.toValid.swapSides, h.total⟩

theorem Route.swapSides (h : G.Route p q) : G.swapSides.Route p q := by
  induction h with
  | refl hp => exact .refl hp
  | edge hw hl => simpa only [swapSides_left, Set.mem_compl_iff, ite_not] using
      (Route.edge hw.swapSides hl).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig
  | add _ _ ih ig => exact ih.add ig

variable (G)

@[simp] theorem swapSides_route : G.swapSides.Route p q ↔ G.Route p q :=
  ⟨fun h => by simpa using h.swapSides, Route.swapSides⟩

@[simp] theorem swapSides_properlyInfinite (A : Set V) :
    G.swapSides.ProperlyInfinite A ↔ G.ProperlyInfinite A := by
  simp only [ProperlyInfinite, swapSides_route]

@[simp] theorem swapSides_clopenSpectrum : G.swapSides.clopenSpectrum = G.clopenSpectrum := by
  ext k
  constructor
  · rintro ⟨u, hu, hl⟩
    exact ⟨u, by simpa using hu.swapSides, hl⟩
  · rintro ⟨u, hu, hl⟩
    exact ⟨u, hu.swapSides, hl⟩

@[simp] theorem swapSides_borelSpectrum [MeasurableSpace V] :
    G.swapSides.borelSpectrum = G.borelSpectrum := by
  ext k
  constructor
  · rintro ⟨u, hu, hm⟩
    exact ⟨u, by simpa using hu.swapSides, hm⟩
  · rintro ⟨u, hu, hm⟩
    exact ⟨u, hu.swapSides, hm⟩

@[simp] theorem swapSides_wordSpectrum : G.swapSides.wordSpectrum = G.wordSpectrum := by
  ext k
  change G.swapSides.Route (stack G.swapSides.left k) (stack G.swapSides.leftᶜ k) ↔
    G.Route (stack G.left k) (stack G.leftᶜ k)
  rw [swapSides_route, swapSides_left, compl_compl]
  exact ⟨Route.symm, Route.symm⟩

end Paper2.Graph

namespace Paper2.Forest

variable {d n t : ℕ} {F : Forest d n}

/-- Keep the same Cantor space, colors and edges. -/
def swapSides (F : Forest d n) : Forest d n where
  V := F.V
  G := F.G.swapSides
  regular := F.regular
  acyclic := F.acyclic

theorem Threshold.swapSides (h : F.Threshold t) : F.swapSides.Threshold t := by
  refine ⟨h.minimal, fun hp => h.noProb (F.G.swapSides_probability.mp hp), ?_, ?_⟩
  · change (F.G.swapSides.clopenSpectrum : Set ℕ) = _
    rw [Graph.swapSides_clopenSpectrum, h.clopen]
  · change (F.G.swapSides.wordSpectrum : Set ℕ) = _
    rw [Graph.swapSides_wordSpectrum, h.words]

/-- Section 10.6. The extra route into Z gives the right-side example.
Interchanging the sides gives the left-side example on the same graph.
ConeForest constructs the blocks and BoxEmbedding supplies the cone. -/
theorem BlockConstruction.prescribedSide [NeZero d] (B : F.BlockConstruction 2)
    (hd : 5 ≤ d) (hz : F.G.Route (Graph.stack F.G.left 1) (Graph.stack B.Z 1))
    (left : Bool) :
    ∃ H : Forest d n, H.Threshold 2 ∧ (H.G.ProperlyInfinite H.G.left ↔ left = true) ∧
      (H.G.ProperlyInfinite H.G.leftᶜ ↔ left = false) := by
  obtain ⟨h, hr, hl⟩ := B.asymmetric hd hz
  cases left with
  | false => exact ⟨F, h, by simp [hl], by simp [hr]⟩
  | true =>
    refine ⟨F.swapSides, h.swapSides, ?_, ?_⟩
    · change F.G.swapSides.ProperlyInfinite F.G.swapSides.left ↔ _
      simp [hr]
    · change F.G.swapSides.ProperlyInfinite F.G.swapSides.leftᶜ ↔ _
      simp [hl]

end Paper2.Forest
