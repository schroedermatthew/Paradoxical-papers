import Mathlib.Probability.ProductMeasure
import Paper11.RowLaw
import Paper11.Words

/-!
# Paper 11: the random marks on a tree (Section 6.5)

The marks are drawn from the root outward. The root gets a random row. A vertex `w` that is entered through its slot `a` along an edge with the mark `r`
gets a row with the mark `r` in the slot `a`, with the conditional probability. Different vertices use independent random choices. The theorem `prob_rows`
is the symmetric formula for the probability that the rows at the vertices of a finite set `S` are prescribed: the product of the weights of the rows,
divided by the product of the slot masses of the edges inside `S`.

The number `pos w c` is the slot of the vertex `w` that belongs to the edge with the color `c`.
-/

namespace Paper11

open Finset MeasureTheory Paper3

variable {Col : Type*} {d : ℕ}

/-- The names of the independent random choices: one for the root, and one for each further vertex, entering slot and entering mark. -/
abbrev Idx (Col : Type*) (d : ℕ) := Option (RWord Col × Fin d × ℤ)

/-- The slot and the mark through which the vertex is entered. -/
def Idx.entry : Idx Col d → Option (Fin d × ℤ)
  | none => none
  | some i => some i.2

/-- The independent random choices. -/
noncomputable def choices (Col : Type*) (hd : 0 < d) : Measure (Idx Col d → Row d) := Measure.infinitePi fun i => Row.law hd (Idx.entry i)

instance (hd : 0 < d) : IsProbabilityMeasure (choices Col hd) := by rw [choices]; infer_instance

/-- The rows at all vertices. -/
def rows (pos : RWord Col → Col → Fin d) (ω : Idx Col d → Row d) (w : RWord Col) : Row d :=
  match _h : Wd.last w with
  | none => ω none
  | some c => Row.fix (pos w c) ((rows pos ω w.parent).mark (pos w.parent c)) (ω (some (w, pos w c, (rows pos ω w.parent).mark (pos w.parent c))))
termination_by w.1.length
decreasing_by exact Wd.length_parent_lt _h

section Rows

variable (pos : RWord Col → Col → Fin d) (ω : Idx Col d → Row d)

theorem rows_nil : rows pos ω RWord.nil = ω none := by
  rw [rows]
  split
  · rfl
  · rename_i c h; exact absurd h (by rw [Wd.last_nil]; exact fun h => by cases h)

theorem rows_of_last {w : RWord Col} {c : Col} (h : Wd.last w = some c) : rows pos ω w =
    Row.fix (pos w c) ((rows pos ω w.parent).mark (pos w.parent c)) (ω (some (w, pos w c, (rows pos ω w.parent).mark (pos w.parent c)))) := by
  rw [rows]
  split
  · rename_i h1; rw [h] at h1; cases h1
  · rename_i c' h1
    rw [h] at h1
    cases h1
    rfl

/-- The two ends of an edge give it the same mark. -/
theorem rows_edge [DecidableEq Col] (w : RWord Col) (c : Col) :
    (rows pos ω (w.neighbor c)).mark (pos (w.neighbor c) c) = (rows pos ω w).mark (pos w c) := by
  have h1 : ∀ {v : RWord Col}, Wd.last v = some c → (rows pos ω v).mark (pos v c) = (rows pos ω v.parent).mark (pos v.parent c) := fun h => by
    rw [rows_of_last pos ω h, Row.mark_fix]
  rcases Wd.edge_cases w c with h | ⟨h, h2⟩
  · rw [h1 h, Wd.neighbor_last h]
  · rw [h1 h, h2]

/-- The rows depend only on the slots at the vertices on the way. -/
theorem rows_congr {pos' : RWord Col → Col → Fin d} {S : Finset (RWord Col)} (hS : Wd.Closed S) (h : ∀ w ∈ S, ∀ c, pos w c = pos' w c) :
    ∀ w ∈ S, rows pos ω w = rows pos' ω w := by
  intro w
  induction w using Wd.induct with
  | h0 => intro _; rw [rows_nil, rows_nil]
  | h1 w c hc ih =>
    intro hw
    rw [rows_of_last pos ω hc, rows_of_last pos' ω hc, ih (hS.2 w hw), h w hw c, h _ (hS.2 w hw) c]

end Rows

/-- The rows `σ` give the two ends of the edge from `w` to its parent the same mark. -/
def Fits (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) (w : RWord Col) : Prop :=
  ∀ c, Wd.last w = some c → (σ w).mark (pos w c) = (σ w.parent).mark (pos w.parent c)

/-- The slot mass of the edge from `w` to its parent; one for the root. -/
def edgeMass (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) (w : RWord Col) : ℚ :=
  match Wd.last w with
  | none => 1
  | some c => χ d ((σ w).mark (pos w c)) / d

theorem edgeMass_pos (hd : 0 < d) (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) (w : RWord Col) : 0 < edgeMass pos σ w := by
  rw [edgeMass]
  split
  · exact one_pos
  · exact div_pos (χ_pos hd _) (by exact_mod_cast hd)

theorem wt_none_pos (ρ : Row d) : 0 < Row.wt none ρ := div_pos (β_pos d _) (by exact_mod_cast d.factorial_pos)

/-- Prescribed rows on a set that contains the parents of its members mean prescribed random choices. -/
theorem rows_eq_iff (pos : RWord Col → Col → Fin d) (ω : Idx Col d → Row d) (σ : RWord Col → Row d) {S : Finset (RWord Col)} (hS : Wd.Closed S) :
    (∀ w ∈ S, rows pos ω w = σ w) ↔ (∀ w ∈ S, Fits pos σ w) ∧ ω none = σ RWord.nil ∧
      ∀ w ∈ S, ∀ c, Wd.last w = some c → (ω (some (w, pos w c, (σ w).mark (pos w c)))).2 = (σ w).2 := by
  constructor
  · intro h
    have h1 : ∀ w ∈ S, Fits pos σ w := fun w hw c hc => by
      rw [← h w hw, ← h _ (hS.2 w hw), rows_of_last pos ω hc, Row.mark_fix]
    refine ⟨h1, ?_, fun w hw c hc => ?_⟩
    · rw [← h _ hS.1, rows_nil]
    · have h2 := h w hw
      rw [rows_of_last pos ω hc, h _ (hS.2 w hw), ← h1 w hw c hc] at h2
      exact ((Row.fix_eq_iff _ _ _ _).1 h2).2
  · rintro ⟨h1, h2, h3⟩ w
    induction w using Wd.induct with
    | h0 => intro _; rw [rows_nil, h2]
    | h1 w c hc ih =>
      intro hw
      rw [rows_of_last pos ω hc, ih (hS.2 w hw), ← h1 w hw c hc]
      exact (Row.fix_eq_iff _ _ _ _).2 ⟨rfl, h3 w hw c hc⟩

/-- **The symmetric formula.** The probability of prescribed rows that fit together, on a finite set of vertices that contains the parents of its members. -/
theorem prob_rows (hd : 0 < d) (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) {S : Finset (RWord Col)} (hS : Wd.Closed S)
    (hσ : ∀ w ∈ S, Fits pos σ w) :
    choices Col hd {ω | ∀ w ∈ S, rows pos ω w = σ w} = ENNReal.ofReal (∏ w ∈ S, Row.wt none (σ w) / edgeMass pos σ w : ℚ) := by
  classical
  -- the random choice that belongs to a vertex
  let i : RWord Col → Idx Col d := fun w => match Wd.last w with
    | none => none
    | some c => some (w, pos w c, (σ w).mark (pos w c))
  let t : Idx Col d → Set (Row d) := fun j => match j with
    | none => {σ RWord.nil}
    | some j => {ρ | ρ.2 = (σ j.1).2}
  have hi0 : i RWord.nil = none := rfl
  have hi1 : ∀ {w c}, Wd.last w = some c → i w = some (w, pos w c, (σ w).mark (pos w c)) := fun {w c} h => by simp only [i, h]
  have hinj : Set.InjOn i S := by
    intro v _ w _ hvw
    rcases hv : Wd.last v with _ | c <;> rcases hw : Wd.last w with _ | c'
    · rw [Wd.last_eq_none.1 hv, Wd.last_eq_none.1 hw]
    · rw [Wd.last_eq_none.1 hv, hi0, hi1 hw] at hvw; cases hvw
    · rw [Wd.last_eq_none.1 hw, hi0, hi1 hv] at hvw; cases hvw
    · rw [hi1 hv, hi1 hw] at hvw
      exact congrArg Prod.fst (Option.some.inj hvw)
  have h1 : {ω : Idx Col d → Row d | ∀ w ∈ S, rows pos ω w = σ w} = Set.pi (S.image i : Finset (Idx Col d)) t := by
    ext ω
    rw [Set.mem_ofPred_eq, rows_eq_iff pos ω σ hS, Set.mem_pi]
    constructor
    · rintro ⟨-, h2, h3⟩ j hj
      obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hj)
      rcases hc : Wd.last w with _ | c
      · rw [Wd.last_eq_none.1 hc, hi0]; exact h2
      · rw [hi1 hc]; exact h3 w hw c hc
    · intro h
      refine ⟨hσ, h none (mem_coe.2 (mem_image.2 ⟨RWord.nil, hS.1, hi0⟩)), fun w hw c hc => ?_⟩
      have h2 := h (i w) (mem_coe.2 (mem_image_of_mem i hw))
      rwa [hi1 hc] at h2
  rw [h1, choices, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, prod_image hinj, Rat.cast_prod,
    ENNReal.ofReal_prod_of_nonneg fun w _ => by exact_mod_cast (div_pos (wt_none_pos (σ w)) (edgeMass_pos hd pos σ w)).le]
  refine prod_congr rfl fun w _ => ?_
  rcases hc : Wd.last w with _ | c
  · have h2 : edgeMass pos σ w = 1 := by
      rw [edgeMass]; split
      · rfl
      · rename_i c h; rw [hc] at h; cases h
    rw [h2, div_one, Wd.last_eq_none.1 hc, hi0]
    exact Row.law_singleton hd none _
  · have h2 : edgeMass pos σ w = χ d ((σ w).mark (pos w c)) / d := by
      rw [edgeMass]; split
      · rename_i h; rw [hc] at h; cases h
      · rename_i c' h; rw [hc] at h; cases h; rfl
    rw [h2, hi1 hc]
    exact Row.law_snd hd rfl

/-- Rows that do not fit together have probability zero. -/
theorem prob_rows_of_not (hd : 0 < d) (pos : RWord Col → Col → Fin d) (σ : RWord Col → Row d) {S : Finset (RWord Col)} (hS : Wd.Closed S)
    (hσ : ¬ ∀ w ∈ S, Fits pos σ w) : choices Col hd {ω | ∀ w ∈ S, rows pos ω w = σ w} = 0 := by
  rw [show {ω : Idx Col d → Row d | ∀ w ∈ S, rows pos ω w = σ w} = ∅ from
    Set.eq_empty_iff_forall_notMem.2 fun ω hω => hσ ((rows_eq_iff pos ω σ hS).1 hω).1, measure_empty]

end Paper11
