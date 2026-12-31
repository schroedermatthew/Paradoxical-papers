import Paper7.RegularParts

/-! # Paper 7, §13.3. The literature route to Proposition 4

MU16 below is an explicit premise, the case of Marks and Unger used
here. The regular subspaces and their two expansion inequalities are
theorems. Proposition4.lean proves the matching directly for the two actions.
-/

noncomputable section
open Set Function Classical SimpleGraph
open Paper7.Arrays.Example (Γ T)
open Paper7.Threshold Paper7.TreeGame Paper7.Exceptional
namespace Paper7.Comeager

variable {V : Type} [TopologicalSpace V] [MeasurableSpace V]

/-- The two tagged left copies share a single right copy. -/
def MatchesOffMeagre (G : SimpleGraph V) : Prop :=
  ∃ R : Bool → Set (V × V), (∀ b, MeasurableSet (R b)) ∧
    (∀ b x y, (x,y) ∈ R b → G.Adj x y) ∧
    (∀ b x y z, (x,y) ∈ R b → (x,z) ∈ R b → y = z) ∧
    (∀ b c x z y, (x,y) ∈ R b → (z,y) ∈ R c → b = c ∧ x = z) ∧
    (∀ b, IsMeagre {x | ¬∃ y, (x,y) ∈ R b}) ∧
    IsMeagre {y | ¬∃ b x, (x,y) ∈ R b}

/-- Required case of Theorem 1.3 of MU16. The finite neighbor sets
have the adjacency descriptions of left_iff and right_iff. -/
def MU16 : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    (G : SimpleGraph W) [G.LocallyFinite],
    MeasurableSet {p : W × W | G.Adj p.1 p.2} →
    (∀ A : Finset (Bool × W), 2*A.card ≤ (fromLeft G A).card) →
    (∀ B : Finset W, 2*B.card ≤ (fromRight G B).card) → MatchesOffMeagre G

theorem matching_of_mu16 [PolishSpace V] [BorelSpace V] {n q : ℕ}
    [MulAction (Γ n) V] [ContinuousConstSMul (Γ n) V]
    (mu : MU16) (part : RegularPart n q V) (hq : 5 ≤ q) : Matching n V := by
  obtain ⟨Z,inv,gd,_,small,h⟩ := part
  let := gd.polishSpace
  let := action Z inv
  obtain ⟨forest,finite,regular⟩ := h
  obtain ⟨a,b⟩ := tagged_expansion _ forest regular hq
  obtain ⟨R,hr,step,left,right,hp,hs⟩ := mu Z (graph n Z) (graph_borel Z inv) a b
  refine ⟨Z,gd,small,inv,R,hr,?_,left,right,hp,hs⟩
  intro c x y e
  obtain ⟨i,hi⟩ := read_edge (step c x y e).symm
  exact ⟨i,congrArg Subtype.val hi⟩

/-- Both conclusions for both actions, with the single literature premise. -/
theorem proposition4_of_mu16 {n : ℕ} (hn : 2 ≤ n) (mu : MU16) :
    Proposition4 n (X n) ∧ Proposition4 n (T n) := by
  let := Arrays.Example.countable n
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  let : MetricSpace (T n) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨x,y⟩ := regular_parts hn
  exact ⟨rooted hn (matching_of_mu16 mu x (by omega)),
    arrays hn (matching_of_mu16 mu y (by omega))⟩

end Paper7.Comeager
