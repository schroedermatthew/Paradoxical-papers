import Paper7.MeetingBinaryTranslate
import Paper7.MeetingLemma

/-!
# Paper 7, §15.5. Extracting the marked types in one tree

Lift each selected path relative to its original root. The translations
supply all physical inputs at each meeting. The load and mark functions
themselves need no measurability hypothesis, because positive flow on
the selected edge is a measurable event.
-/

noncomputable section
open Function Set Classical MeasureTheory Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame

variable {p : EdgeField 2} {g t : X 2 → Palette 2} {d : X 2 → ℕ}
  {load : X 2 → Scores.Load} {mark : X 2 → Bool}

namespace Meetings
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (M : Meetings μ p g t)
  (meet : Binary.Rule t load mark)

/-- Group coordinate of a selected vertex relative to level zero. -/
def address : ℕ → Ω → Γ 2
  | 0, _ => 1
  | k+1, z => Binary.forward t (M.vertex 0 z) (address k z)

theorem address_type (k : ℕ) (z : Ω) :
    M.address k z • M.vertex 0 z = M.vertex k z := by
  induction k with
  | zero => exact one_smul _ _
  | succ k ih => rw [address,Binary.forward,mul_smul,ih,generator_turn,M.step]

theorem binary_selected (k h : ℕ) (z : Ω) (x : X 2) (a : Γ 2)
    (ha : a • x = M.vertex (k+h) z) : (Binary.tree x meet).Selected h a := by
  induction h generalizing z a with
  | zero => trivial
  | succ h ih =>
    have branch (b : Fin 2) : Binary.forward t x (Binary.pred x a b) = a ∧
        (Binary.tree x meet).Selected h (Binary.pred x a b) := by
      have hi := (Binary.colors (a • x) b).property
      rw [ha] at hi
      obtain ⟨c,hc,ht⟩ := M.input_type (k+h) z _ hi
      constructor
      · rw [Binary.chosen,ha]
        exact ht
      · apply ih (M.move (k+h) c z)
        rw [Binary.pred_type,ha]
        exact hc
    exact ⟨(branch 0).1,(branch 1).1,(branch 0).2,(branch 1).2⟩

variable (pos : ∀ x, 0 < (load x).flow ↔ 0 < p (t x) (turn (t x) x))

include pos in
theorem binary_positive (k : ℕ) (z : Ω) :
    0 < (load (M.address k z • M.vertex 0 z)).flow ↔ 0 < M.amount k z := by
  rw [M.address_type,pos,M.step]
  rfl

def binaryProcess (P : Propagation p g t d)
    (pos : ∀ x, 0 < (load x).flow ↔ 0 < p (t x) (turn (t x) x))
    (meet : Binary.Rule t load mark) : Scores.Process Ω (Γ 2) (X 2) μ where
  tree z := Binary.tree (M.vertex 0 z) meet
  vertex := M.address
  chain _ _ := rfl
  distance z a := d (a • M.vertex 0 z)
  descend k z h := by
    rw [M.address_type,M.address_type]
    exact M.descent P k z (fun e => ((M.binary_positive pos k z).mpr e).ne' h)
  persist k z h := (M.binary_positive pos _ _).mpr
    (M.persist P k z ((M.binary_positive pos _ _).mp h))
  meas k := by
    have e : {z | (load (M.address k z • M.vertex 0 z)).flow = 0} =
        {z | 0 < M.amount k z}ᶜ := by
      ext z
      simpa using not_congr (M.binary_positive pos k z)
    change MeasurableSet {z | (load (M.address k z • M.vertex 0 z)).flow = 0}
    rw [e]
    exact (measurableSet_lt measurable_const (M.measurable_amount P k)).compl
  selected k h z := M.binary_selected meet k h z _ _ (M.address_type _ _)
  translate := M.translate
  preserves := M.translate_preserves
  cover k h z a ha := by
    have hb := (Binary.below_iff meet (M.vertex 0 z) h (M.address (k+h) z) _).mpr ⟨a,ha,rfl⟩
    rw [M.address_type] at hb
    obtain ⟨i,hi⟩ := (M.below_iff_translate k h z _).mp hb
    refine ⟨i,?_⟩
    change (load (a • M.vertex 0 z)).flow =
      (load (M.address k (M.translate k h i z) • M.vertex 0 (M.translate k h i z))).flow
    rw [M.address_type,hi]

end Meetings

/-- The tree is rooted at a single type x. For each prescribed depth the
center can be chosen anywhere in that tree, as in Proposition 6. -/
theorem binary_meetings (P : Propagation p g t d) (load : X 2 → Scores.Load)
    (mark : X 2 → Bool)
    (pos : ∀ x, 0 < (load x).flow ↔ 0 < p (t x) (turn (t x) x))
    (meet : ∀ x i j, i ∈ (star x).inc → j ∈ (star x).inc → i ≠ j →
      t (turn i x) = i → t (turn j x) = j →
      0 < (load (turn i x)).flow → 0 < (load (turn j x)).flow →
      Scores.Meeting (load (turn i x)) (load (turn j x)) (load x) (mark x)) :
    ∃ x : X 2, ∀ r : ℕ, ∃ (a : Γ 2) (A : Finset (X 2)),
      (2 * 2^r + 4) / 5 ≤ A.card ∧ ∀ y ∈ A, BinaryBelow r (a • x) y ∧ mark y = true := by
  obtain ⟨Y,μ,prob,⟨M⟩⟩ := successive_meetings P
  have rule : Binary.Rule t load mark := meet
  obtain ⟨z,hz⟩ := Scores.proposition6_of_process (M.binaryProcess P pos rule)
  refine ⟨M.vertex 0 z,fun r => ?_⟩
  obtain ⟨a,ha⟩ := hz r
  exact ⟨a,(Binary.tree (M.vertex 0 z) rule).markedKinds r a,ha,
    fun y hy => (Binary.marked_iff rule _ _ _ y).mp hy⟩

end Paper7.TreeGame
