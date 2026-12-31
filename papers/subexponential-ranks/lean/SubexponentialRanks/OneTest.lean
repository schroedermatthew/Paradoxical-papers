import SubexponentialRanks.Parameters
import SubexponentialRanks.Segment
import SubexponentialRanks.Tags

/-! # §4. Proposition 3 from a single successful test -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

open Marking
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

theorem marking_data (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) {w : X → ℕ}
    (m : Measurable w) (pass : ∀ x, Pass R univ w x) : Nonempty (Data R) := by
  obtain ⟨v,mv,k,d⟩ := adjust G F m pass
  choose L ε l e a b using parameters
  let T (i) := (make_stage G F acyclic mv k d i (l i) (e i)).some
  obtain ⟨g,mg,p,s,pay⟩ := entrance G mv T
  obtain ⟨t,mt,h,hit,cap⟩ := tags (borel G mv) T mg s
  refine ⟨v,g,t,mv,mg,mt,h,fun i => (T i).H,fun i => (T i).test,
    fun i => (T i).positive,ε,fun i => L i,
    fun i => Orbit.J (i+1) (L i),a,b,fun z _ _ i => p (z i),?_,?_⟩
  · exact fun z r w i n => segment (e i) (T i) p (s i) (pay i) h (cap i)
      z r (bounded_path r w) n
  intro z r w i low avoid n
  have y (j) := bounded_path r w j
  have q (j) := s i _ (y j) (low j)
  let S (x) := Y R v x ∧ g x ≤ i+1 ∧ free t i x
  have bound := missed_bound (P := (T i).P) (S := S) (M := fun x => t x = i+1)
    (fun x c => hit i x c.1 c.2.1 c.2.2) z avoid (T i).positive
    (fun j => (T i).score _ (q j) _ (q _) (r j)) n
  have eq (j) : S (z j) ↔ free t i (z j) := ⟨fun u => u.2.2,fun u => ⟨y j,low j,u⟩⟩
  unfold number at bound
  simp_rw [eq] at bound
  exact bound

/-- The ambient type can be the induced standard Borel space of a Borel domain. -/
theorem proposition3 (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) {w : X → ℕ}
    (m : Measurable w) (pass : ∀ x, Pass R univ w x) :
    (∃ v, Unbounded R v) ∧ ∃ u, Ranks R u :=
  proposition3_of_marks G (marking_data G F acyclic m pass).some

#print axioms proposition3

end SubexponentialRanks
