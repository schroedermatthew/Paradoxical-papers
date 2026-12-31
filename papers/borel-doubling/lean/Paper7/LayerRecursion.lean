import Paper7.LayerRecursionChain

/-!
# Paper 7, §14.4. One sequence of compatible layers with invariant law

The labels are in the intersection of the nested sets H_w D(K). Each
prescribed selection thus holds on actual labels, without taking a limit
through a Borel selector. Cyclic shifts range over all physical parents.
-/

noncomputable section
open MeasureTheory Set Function
namespace Paper7.Layer

variable {G I : Type} [Group G] {n : ℕ}

/-- The same probability and same label space serve every level. -/
structure Realization (j : I → Cyclic n × G →* G) (selected : List I → free G → I)
    (good : List I → free G → Prop) where
  word : ℕ → List I
  letter : ℕ → I
  root : word 0 = []
  extend : ∀ k, word (k+1) = word k ++ [letter k]
  length : ∀ k, (word k).length = k
  Y : Set (free G)
  ne : Y.Nonempty
  compact : IsCompact Y
  chosen : ∀ k x, x ∈ Y → selected (word k) x = letter k
  valid : ∀ k x, x ∈ Y → good (word k) x
  μ : Measure Y
  prob : IsProbabilityMeasure μ
  move : ℕ → Cyclic n → Y → Y
  act : ∀ k b x, (move k b x : free G) = arm j (word k) (letter k) b • x.val
  preserves : ∀ k b, MeasurePreserving (move k b) μ μ

variable {j : I → Cyclic n × G →* G} {selected : List I → free G → I}
    {good : List I → free G → Prop}

/-- Selection recursion from the factor partition result, with no
equivariance assumption on the selector itself. -/
theorem choose_layers [Countable G] [MeasurableSpace I] [NeZero n]
    (marks : Partition j) (h : Choice j selected good) :
    Nonempty (Realization j selected good) := by
  obtain ⟨A⟩ := chain marks h
  obtain ⟨ne,ck,st,μ,hμ,hp⟩ := LayerProbability.layers A.motion A.sets A.nested
    (fun k => (A.stage k).nonempty) (fun k => (A.stage k).compact)
    A.motion_later (Nat.pos_of_ne_zero (NeZero.ne n)) A.motion_order A.motion_comm
  let move := fun (k : ℕ) (b : Cyclic n) =>
    (LayerProbability.induced st k : A.Y → A.Y)^[b.toAdd.val]
  refine ⟨⟨A.word,A.letter,A.root,A.extend,A.length,A.Y,ne,ck,A.chosen,A.valid h.stable,
    μ,hμ,move,?_,fun k b => (hp k).iterate _⟩⟩
  intro k b x
  have e := LayerProbability.induced_iterate st k b.toAdd.val x
  rw [A.motion_iterate,Chain.generator_pow] at e
  exact e

namespace Realization
variable (A : Realization j selected good)

theorem move_one (k) (x : A.Y) : A.move k 1 x = x := by
  apply Subtype.ext
  rw [A.act,map_one,one_smul]

/-- Every input, including the input at the unshifted label, has the
specified child and is good. -/
theorem parents (k : ℕ) (b : Cyclic n) (x : A.Y) :
    let y := arm j (A.word k) (A.letter k) b • x.val
    selected (A.word k) y = A.letter k ∧ good (A.word k) y := by
  dsimp only
  rw [← A.act]
  exact ⟨A.chosen k _ (A.move k b x).property,A.valid k _ (A.move k b x).property⟩

/-- All elements of the finite prefix subgroup act on the chosen label
space by maps preserving the same probability. -/
theorem subgroup (k : ℕ) (a : G) (ha : a ∈ H j (A.word k)) :
    ∃ T : A.Y → A.Y, MeasurePreserving T A.μ A.μ ∧
      ∀ x, (T x : free G) = a • x.val := by
  induction k generalizing a with
  | zero =>
    rw [A.root,H_nil,Subgroup.mem_bot] at ha
    exact ⟨id,MeasurePreserving.id _,fun x => by rw [ha,one_smul];rfl⟩
  | succ k ih =>
    rw [A.extend,H_snoc] at ha
    obtain ⟨g,hg,b,rfl⟩ := ha
    obtain ⟨T,pt,ht⟩ := ih g hg
    refine ⟨T ∘ A.move k b,pt.comp (A.preserves k b),fun x => ?_⟩
    rw [comp_apply,ht,A.act,mul_smul]

/-- Equality of laws for arbitrary measurable observations of the
selected outputs. The observation may vary from one level to the next. -/
theorem marginal {E : Type} [MeasurableSpace E] (k : ℕ) (b : Cyclic n)
    (read : A.Y → E) (mr : Measurable read) :
    A.μ.map (read ∘ A.move k b) = A.μ.map read := by
  rw [← Measure.map_map mr (A.preserves k b).measurable,(A.preserves k b).map_eq]

end Realization
end Paper7.Layer
