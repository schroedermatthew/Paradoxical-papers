import Paper7.BandRelation
import Paper7.BandLinks
import Paper7.BundleGraph

/-! # Paper 7, §§12.2–12.3. Measure-preserving changes of root -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Classical Function Set MeasureTheory
namespace Paper7.TreeGame.Port.Templates
variable {n : ℕ} {P : Templates n} {c : Palette n} {x y z : Ω n}

theorem Adj.symm (h : P.Adj c x y) : P.Adj c y x := Or.symm h
theorem Adj.unique (h : P.Adj c x y) (k : P.Adj c x z) : y = z := by
  rcases h with h|h <;> rcases k with k|k
  · exact h.right k
  · exact ((P.label x).unique h.ends.1 k.ends.2).elim
  · exact ((P.label x).unique k.ends.1 h.ends.2).elim
  · exact h.left k

theorem Adj.opposite (h : P.Adj c x y) : Opp (P.label x) c (P.label y) :=
  h.elim (fun a => .inr a.ends) (fun a => .inl a.ends.symm)

theorem Adj.lip (h : P.Adj c x y) : heightLabel (word x) ≤ heightLabel (word y) + 1 := by
  rcases h with ⟨b,_,_,e,_⟩ | ⟨b,_,_,e,_⟩ <;> rw [e] <;> cases b <;> simp [heightLabel] <;> omega

variable (P)
def go (c : Palette n) (x : Ω n) :=
  if h : ∃ y, P.Adj c x y then h.choose else x

theorem travel (c : Palette n) (x : Ω n) :
    P.Adj c x (P.go c x) ∨ ((¬∃ y, P.Adj c x y) ∧ P.go c x = x) := by
  unfold go
  split
  · rename_i h
    exact .inl h.choose_spec
  · exact .inr ⟨by assumption,rfl⟩

theorem via (h : P.Adj c x y) : P.go c x = y :=
  (P.travel c x).elim (fun k => k.unique h) fun k => (k.1 ⟨_,h⟩).elim

theorem inverse (c : Palette n) : Involutive (P.go c) := by
  intro x
  rcases P.travel c x with h|h
  · exact P.via h.symm
  · rw [h.2,h.2]

theorem go_meas (c : Palette n) : Measurable (P.go c) :=
  (Bundle.graph _ (P.meas_adj c) (fun _ _ _ h k => Adj.unique h k)).2 _ (P.travel c)

theorem stationary (hn : 2 ≤ n) :
    ∃ μ : Measure (Ω n), IsProbabilityMeasure μ ∧
      ∀ c, MeasurePreserving (P.go c) μ μ := by
  let : Nonempty (Key n) := ⟨([],⟨0,by omega⟩)⟩
  obtain ⟨μ,hm,ok⟩ := Bundle.probability (weight n) (fun k => w_pos hn k.1) (sum_weight hn)
  exact ⟨μ,hm,fun c => ok _ (P.go_meas c) (P.inverse c)
    (P.jumps c _ fun x => (P.travel c x).imp_right And.right)⟩

/-- Absent colors are internal fixed points for the balance law. Only
outgoing slots without a matched internal neighbor lead to the exterior. -/
def inner (x : Ω n) (c : Palette n) := (∃ y, P.Adj c x y) ∨ ¬(P.label x).has c

theorem inner_meas (c : Palette n) : MeasurableSet {x | P.inner x c} :=
  (Bundle.graph _ (P.meas_adj c) (fun _ _ _ h k => Adj.unique h k)).1.union
    ((Set.to_countable {s : Star n | ¬s.has c}).measurableSet.preimage P.meas_label)

theorem closed (h : P.inner x c) : P.inner (P.go c x) c := by
  rcases P.travel c x with a|a
  · exact .inl ⟨_,a.symm⟩
  · rwa [a.2]

theorem stay (h : ¬P.inner x c) : P.go c x = x :=
  ((P.travel c x).resolve_left fun a => h (.inl ⟨_,a⟩)).2

theorem lip (x : Ω n) (c : Palette n) :
    heightLabel (word x) ≤ heightLabel (word (P.go c x)) + 1 := by
  rcases P.travel c x with h|h
  · exact h.lip
  · rw [h.2]; omega

end Paper7.TreeGame.Port.Templates
