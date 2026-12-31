import Paper7.CoveredLinks

/-! # Paper 7, §12.3. The measurable interior edge relation -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Classical Function Set MeasureTheory
open Paper7.TreeGame.Port (m Offset m_pos)
open scoped Paper7.TreeGame.Port
namespace Paper7.TreeGame.Covered
variable {n : ℕ} {ρ : Reservations}

instance borelSample (n : ℕ) : StandardBorelSpace (Ω n ρ) := by
  have h : MeasurableSet {p : Key n × ℝ | 0 ≤ p.2 ∧ p.2 < weight n ρ p.1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_of_countable (weight n ρ)).comp measurable_fst))
  exact h.standardBorel

namespace Scheme
variable (P : Scheme n ρ)

def Adj (c : Palette n) (x y : Ω n ρ) := P.Link c x y ∨ P.Link c y x

theorem meas_label : Measurable P.label :=
  (measurable_of_countable (fun k : Key n => P.s (pattern ρ k.1) k.2)).comp measurable_subtypeVal.fst

theorem meas_link (c : Palette n) : MeasurableSet {z : Ω n ρ × Ω n ρ | P.Link c z.1 z.2} := by
  have mk : Measurable (key (n := n) (ρ := ρ)) := measurable_subtypeVal.fst
  have mt : Measurable (time (n := n) (ρ := ρ)) := measurable_subtypeVal.snd
  have place (j : ℕ) : Measurable (fun x : Ω n ρ => time x + j * W n ρ (word x)) :=
    mt.add (measurable_const.mul ((measurable_of_countable (weight n ρ)).comp mk))
  have ms : Measurable (fun z : Ω n ρ × Ω n ρ => (key z.1,key z.2)) :=
    (mk.comp measurable_fst).prodMk (mk.comp measurable_snd)
  let R (b : Bool) (j k : ℕ) (a : Key n × Key n) :=
    a.2.1 = b :: a.1.1 ∧ j < m n b ∧ k < up n ρ a.2.1 ∧
      c = (P.input b j a.1.2).succ ∧ c = (P.output k a.2.2).succ
  simp only [Link,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => ?_
  have mr := ((Set.to_countable {a | R b j k a}).measurableSet.preimage ms).inter
    (measurableSet_eq_fun ((place j).comp measurable_fst) ((place k).comp measurable_snd))
  convert mr using 1
  ext z
  simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,Function.comp_apply,R,word,off,and_assoc]

theorem meas_adj (c : Palette n) : MeasurableSet {z : Ω n ρ × Ω n ρ | P.Adj c z.1 z.2} :=
  (P.meas_link c).union ((P.meas_link c).preimage (measurable_snd.prodMk measurable_fst))

theorem jumps (c : Palette n) (f : Ω n ρ → Ω n ρ) (h : ∀ x, P.Adj c x (f x) ∨ f x = x) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ x, (f x).val.2 - x.val.2 ∈ D := by
  let F := fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
    z.1.1 * W n ρ z.1.2 - z.2.1 * W n ρ z.2.2
  refine ⟨insert 0 (range F),(countable_range F).insert _,fun x => ?_⟩
  change time (f x) - time x ∈ _
  rcases h x with (⟨b,j,k,_,_,_,_,_,eq⟩|⟨b,j,k,_,_,_,_,_,eq⟩)|eq
  · exact Or.inr ⟨((j,word x),(k,word (f x))),by dsimp [F]; linarith⟩
  · exact Or.inr ⟨((k,word x),(j,word (f x))),by dsimp [F]; linarith⟩
  · rw [eq,sub_self]
    exact Set.mem_insert _ _

end Scheme
end Paper7.TreeGame.Covered


namespace Paper7.TreeGame.Covered.Scheme
variable {n : ℕ} {ρ : Reservations} {P : Scheme n ρ} {c : Palette n} {x y z : Ω n ρ}

theorem Adj.symm (h : P.Adj c x y) : P.Adj c y x := Or.symm h
theorem Adj.unique (h : P.Adj c x y) (k : P.Adj c x z) : y = z := by
  rcases h with h|h <;> rcases k with k|k
  · exact h.right k
  · exact ((P.label x).unique h.ends.1 k.ends.2).elim
  · exact ((P.label x).unique k.ends.1 h.ends.2).elim
  · exact h.left k

theorem Adj.opposite (h : P.Adj c x y) : Opp (P.label x) c (P.label y) :=
  h.elim (fun a => .inr a.ends) (fun a => .inl a.ends.symm)

variable (P)
def go (c : Palette n) (x : Ω n ρ) :=
  if h : ∃ y, P.Adj c x y then h.choose else x

theorem travel (c : Palette n) (x : Ω n ρ) :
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
    ∃ μ : Measure (Ω n ρ), IsProbabilityMeasure μ ∧
      ∀ c, MeasurePreserving (P.go c) μ μ := by
  let : Nonempty (Key n) := ⟨([],⟨0,by omega⟩)⟩
  obtain ⟨μ,hm,ok⟩ := Bundle.probability (weight n ρ) (fun k => w_pos ρ hn k.1) (sum_weight ρ hn)
  exact ⟨μ,hm,fun c => ok _ (P.go_meas c) (P.inverse c)
    (P.jumps c _ fun x => (P.travel c x).imp_right And.right)⟩

/-- Absent colors are internal fixed points for the balance law. Only
outgoing slots without a matched internal neighbor lead to the exterior. -/
def inner (x : Ω n ρ) (c : Palette n) := (∃ y, P.Adj c x y) ∨ ¬(P.label x).has c

theorem inner_meas (c : Palette n) : MeasurableSet {x | P.inner x c} :=
  (Bundle.graph _ (P.meas_adj c) (fun _ _ _ h k => Adj.unique h k)).1.union
    ((Set.to_countable {s : Star n | ¬s.has c}).measurableSet.preimage P.meas_label)

theorem closed (h : P.inner x c) : P.inner (P.go c x) c := by
  rcases P.travel c x with a|a
  · exact .inl ⟨_,a.symm⟩
  · rwa [a.2]

theorem stay (h : ¬P.inner x c) : P.go c x = x :=
  ((P.travel c x).resolve_left fun a => h (.inl ⟨_,a⟩)).2

end Paper7.TreeGame.Covered.Scheme


