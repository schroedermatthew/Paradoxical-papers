import RandomFinitePartitions.RawGraph
import Paper10.FreeForest
import Paper10.Bernoulli

/-! # §5. The free part of the interval Bernoulli shift -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

open Paper10

abbrev Γ := FreeGroup Bool
abbrev V := FreePart Γ
def S := letters Bool
def R := (actionGraph S V).Adj
def μ := freeMeasure Γ

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
instance : Nonempty V := nonempty_of_isProbabilityMeasure μ

theorem mp (s : Γ) : MeasurePreserving (fun x : V => s • x) μ μ :=
  measurePreserving_smul_free measurable_translate measurePreserving_translate product_free _

theorem free : FreeAction Γ V := freeAction_freePoints

theorem edge {x y} : R x y ↔ ∃ s ∈ S, s • x = y :=
  actionGraph_adj isGenerating_letters free

theorem four : S.card = 4 := by simp [S,card_letters]

theorem forest : (actionGraph S V).IsAcyclic := acyclic_letters free

theorem degree (x : V) : {y | R x y}.ncard = 4 := by
  change deg (actionGraph S V) x = 4
  exact (actionGraph_deg isGenerating_letters free _).trans four

theorem graph : Adjacency.Graph R where
  symmetric _ _ e := SimpleGraph.Adj.symm e
  test := by
    simp_rw [edge]
    exact Measurable.exists fun s => measurable_const.and
      (((mp s).measurable.comp measurable_fst).eq measurable_snd)
  finite := actionGraph_finite isGenerating_letters free
  degree := ⟨4,fun x => (degree x).le⟩

abbrev E := graph.component
abbrev B := graph.metric

theorem related {x y : V} (a : E.r x y) : ∃ g : Γ, g • x = y := by
  obtain ⟨n,h⟩ := a
  induction n generalizing x with
  | zero => exact ⟨1,(one_smul Γ x).trans h⟩
  | succ n ih =>
    obtain ⟨z,b,k⟩ := h
    obtain ⟨g,rfl⟩ := ih k
    rcases b with rfl|e
    · exact ⟨g,rfl⟩
    obtain ⟨s,_,rfl⟩ := edge.mp e
    exact ⟨g*s,mul_smul _ _ _⟩

theorem change_one {s : Γ} (h : s ∈ S) (g : Γ) :
    (s*g).norm+1 = g.norm ∨ g.norm+1 = (s*g).norm := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  rw [FreeGroup.norm,FreeGroup.toWord_mk_mul_eq,FreeGroup.norm]
  split
  · next e =>
      cases t : g.toWord with
      | nil => simp [t] at e
      | cons a l => simp
  · simp

end RandomFinitePartitions.Example
