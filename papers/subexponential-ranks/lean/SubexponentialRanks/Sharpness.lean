import SubexponentialRanks.ShiftGap
import SubexponentialRanks.Subdivision

/-! # §6.3. Theorem B for every positive subdivision length -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

open Subdivision
def height : Γ →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

theorem pos_word {x y : Shift.V} (a : Relation.TransGen (base T) x y) :
    ∃ g : Γ, g • x = y ∧ 0 < (height g).toAdd := by
  have b (t) : (height (generator t)).toAdd = 1 := by simp [height,generator]
  induction a with
  | single h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,show generator i • x = _ from rfl,by rw [b]; decide⟩
  | tail _ e ih =>
    obtain ⟨g,h,p⟩ := ih
    obtain ⟨i,rfl⟩ := e
    exact ⟨generator i * g,by rw [mul_smul,h]; rfl,by
      rw [map_mul]
      change 0 < (height (generator i)).toAdd + (height g).toAdd
      rw [b]
      omega⟩

theorem no_cycle (x : Shift.V) : ¬ Relation.TransGen (base T) x x := by
  intro e
  obtain ⟨g,h,b⟩ := pos_word e
  have q : g = 1 := by by_contra n; exact freeAction_freePoints g n x h
  simp [q] at b

abbrev space := Subdivision.V Shift.V
abbrev graph (K : ℕ) := edge T K

theorem theoremB (K : ℕ) (p : 0 < K) :
    Measurable (fun z : space × space => graph K z.1 z.2) ∧
    (∀ x, {y | graph K x y}.Finite ∧ {y | graph K x y}.ncard ≤ 2) ∧
    (∀ x, {y | graph K y x}.Finite ∧ {y | graph K y x}.ncard ≤ 2) ∧
    (∀ x, ¬ Relation.TransGen (graph K) x x) ∧
    (¬ ∃ u, Ranks (graph K) u) ∧
    ∀ n x, (walks (graph K) n x).ncard ≤ 2^((n+K-1)/K) ∧
      (walks (flip (graph K)) n x).ncard ≤ 2^((n+K-1)/K) :=
  ⟨test T K (fun i => (pres i).measurable),outgoing T K,incoming T K,
    acyclic T K no_cycle,obstruction T K pres lemma8 p,counts T K p⟩

theorem base_local : LocallyFinite (base T) :=
  ⟨Measurable.exists fun i => measurable_snd.eq ((pres i).measurable.comp measurable_fst),
    fun x => (finite_range (fun i => T i x)).subset (by
      rintro y ⟨i,rfl⟩
      exact mem_range_self _)⟩

theorem base_obstruction : ¬ ∃ u, Ranks (base T) u := by
  apply no_ranks_subdivision (T := fun b => T b) pres lemma8 (a := id) measurable_id
    (show 0 < 1 by decide)
  intro x b
  let z (i : ℕ) := if i = 0 then x else T b x
  refine ⟨z,rfl,by simp [z],?_⟩
  intro i h
  obtain rfl : i = 0 := by omega
  exact ⟨b,by simp [z]⟩

#print axioms theoremB
#print axioms base_obstruction

end SubexponentialRanks.Shift
