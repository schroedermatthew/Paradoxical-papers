import Paper7.Matching
import Paper7.TreeSpace
import Paper7.ForestExpansion

/-! # Paper 7, §13.3. The generator graph of the free action is a forest -/

noncomputable section
open Set Function Classical SimpleGraph
open Paper7.Arrays.Example (Γ Factor gen step step_mul_self step_injective)
open Paper7.Threshold
open Paper7.TreeGame (generator)

namespace Paper7.Comeager
variable {n : ℕ} {V : Type} [MulAction (Γ n) V]

abbrev graph (n : ℕ) (V : Type) [MulAction (Γ n) V] :=
  orbitGraph (X := V) (generator (n := n))

theorem flip_edge (i : Palette n) (x : V) :
    generator i • generator i • x = x := by
  rw [← mul_smul,generator,step_mul_self,one_smul]

theorem read_edge {x y : V} (h : (graph n V).Adj x y) :
    ∃ i : Palette n, generator i • y = x := by
  obtain ⟨i,e⟩ := h.2
  exact ⟨i,e.elim (fun a => by rw [← a,flip_edge]) id⟩

abbrev Normal (n : ℕ) :=
  Monoid.CoprodI.Word (fun _ : Palette n => Factor)

def advance (i : Palette n) (x : V) := generator i • x

/-- A trail spells a reduced word, since reading the same generator
twice would repeat the undirected edge. The first letter is at x. -/
theorem read_trail {x y : V} (p : (graph n V).Walk x y) (hp : p.IsTrail) :
    ∃ w : Normal n, w.prod • y = x ∧
      Paper2.Rooted.Live (advance (n := n)) y (w.toList.map Sigma.fst) ∧
      Paper2.Marks.walk (advance (n := n)) (w.toList.map Sigma.fst) y = x ∧
      (w.fstIdx = none → p.Nil) ∧
      ∀ i : Palette n, w.fstIdx = some i → s(x, generator i • x) ∈ p.edges := by
  induction p with
  | nil =>
    refine ⟨.empty,by rw [Monoid.CoprodI.Word.prod_empty,one_smul],trivial,rfl,fun _ => .nil,?_⟩
    intro i h
    cases h
  | @cons x z y e p ih =>
    obtain ⟨trail,fresh⟩ := (Walk.isTrail_cons e p).mp hp
    obtain ⟨i,hi⟩ := read_edge e
    obtain ⟨w,hw,live,stop,_,first⟩ := ih trail
    have ne : w.fstIdx ≠ some i := by
      intro eq
      have mem := first i eq
      rw [hi,Sym2.eq_swap] at mem
      exact fresh mem
    have hn : gen ≠ 1 := by decide
    refine ⟨Monoid.CoprodI.Word.cons gen w ne hn,?_,⟨live,?_⟩,?_,?_,?_⟩
    · rw [Monoid.CoprodI.Word.prod_cons,mul_smul,hw]
      exact hi
    · change generator i • Paper2.Marks.walk (advance (n := n)) (w.toList.map Sigma.fst) y ≠
        Paper2.Marks.walk (advance (n := n)) (w.toList.map Sigma.fst) y
      rw [stop,hi]
      exact e.1
    · change generator i • Paper2.Marks.walk (advance (n := n)) (w.toList.map Sigma.fst) y = x
      rw [stop,hi]
    · simp
    · intro j hj
      simp only [Monoid.CoprodI.Word.fstIdx_cons,Option.some.injEq] at hj
      subst j
      have he : generator i • x = z := by rw [← hi,flip_edge]
      rw [he]
      simp

theorem free_forest (free : ∀ x : V, ∀ g : Γ n, g • x = x → g = 1) :
    (graph n V).IsAcyclic := by
  intro x p cycle
  obtain ⟨w,hw,_,_,nil,_⟩ := read_trail p cycle.isCircuit.isTrail
  have e : w = .empty := (Monoid.CoprodI.Word.equiv).symm.injective (free x w.prod hw)
  exact cycle.not_nil (nil (by rw [e];rfl))

end Paper7.Comeager
