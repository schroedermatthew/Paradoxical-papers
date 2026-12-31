import Paper2.Determinacy
import BorelDet

/-!
# Martin's theorem on the full tree of natural-number plays

The game library stores a strategy on each position of the player's turn
and tests all infinite branches through the strategy subtree. Appendix A
uses total functions on finite histories. We extend a strategy arbitrarily
on the other player's turns and check every prefix of a following play.
-/

namespace Paper2.EdgeGame
open GaleStewartGame Descriptive Stream'.Discrete
open scoped MeasureTheory

namespace Martin

/-- All finite histories are legal. The payoff is pulled back along the
inclusion of the body of the full tree into Baire space. -/
def fullGame (A : Set (Play ℕ)) : Game ℕ where
  tree := ⊤
  payoff := {x | x.val ∈ A}

theorem measurable_payoff {A : Set (Play ℕ)} (ha : MeasurableSet A) :
    MeasurableSet[borel _] (fullGame A).payoff := by
  have hb : MeasurableSet[borel (Play ℕ)] A := by rwa [← BorelSpace.measurable_eq]
  have hc : Continuous (fun x : Tree.body (⊤ : tree ℕ) => (x.val : Play ℕ)) :=
    continuous_subtypeVal
  exact hc.borel_measurable hb

variable {p : Player}

/-- The value at a history of the wrong parity is immaterial. -/
noncomputable def history (s : Strategy (⊤ : tree ℕ) p) : HistoryStrategy := by
  classical
  exact fun y => if h : IsPosition y p then
    (s ⟨y,CompleteSublattice.mem_top⟩ h).val else 0

theorem compatible (s : Strategy (⊤ : tree ℕ) p) (u : Play ℕ)
    (hu : Follows p.toNat (history s) u) :
    (u : Stream' ℕ) ∈ Tree.body s.pre.subtree := by
  intro x hx
  refine ⟨CompleteSublattice.mem_top,fun {y} {a} hpre hp => ?_⟩
  obtain ⟨hy,ha⟩ := principalOpen_concat.mp (principalOpen_mono hpre hx)
  have pref : y = List.ofFn (before u y.length) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_ofFn]
    exact ((principalOpen_index _ _).mp hy i hi).symm
  have idx : 2 * (y.length / 2) + p.toNat = y.length := by
    unfold IsPosition at hp
    omega
  have he := hu (y.length / 2)
  rw [idx,← pref] at he
  apply Set.mem_singleton_iff.mpr
  apply Tree.ExtensionsAt.ext
  exact ha.symm.trans (he.trans (by simp [history,hp]))

end Martin

/-- Determinacy on pruned trees implies the alternating-history formulation
used by the integer edge game. -/
theorem of_martin
    (martin : ∀ {G : Game ℕ}, MeasurableSet[borel _] G.payoff →
      Tree.IsPruned G.tree → G.IsDetermined) : BorelDeterminacy := by
  intro A ha
  obtain ⟨p,s,hwin⟩ := martin (G := Martin.fullGame A)
    (Martin.measurable_payoff ha) Tree.top_isPruned
  cases p with
  | zero =>
    refine Or.inl ⟨Martin.history s,fun u hu => ?_⟩
    obtain ⟨x,hx,he⟩ := hwin (Martin.compatible s u hu)
    exact he ▸ (show (x.val : Play ℕ) ∈ A from hx)
  | one =>
    refine Or.inr ⟨Martin.history s,fun u hu => ?_⟩
    obtain ⟨x,hx,he⟩ := hwin (Martin.compatible s u hu)
    exact he ▸ (show (x.val : Play ℕ) ∉ A from hx)

/-- Martin's theorem in the precise form used by Appendix A. -/
theorem borelDeterminacy : BorelDeterminacy := by
  apply of_martin
  intro G h p
  exact GaleStewartGame.borel_determinacy h p

end Paper2.EdgeGame
