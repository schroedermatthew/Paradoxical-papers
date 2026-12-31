import Paper11.Kinds
import Paper3.ChargesTerminal

/-!
# Paper 11: the two forests (Sections 3 and 6.1)

The numbers `d` and `m` and the vectors `a0`, `a1`, `g` fix the two forests `i = false` (the forest with index 0) and `i = true` (index 1). The levels are
`0, …, 2 m`. Level `j` lies on side `i` for even `j` and on the other side for odd `j`. The vertices of level `2 m` are the terminals. The allowed stars are
those of Paper 3 (`partialVisStar`): level 0 has `d` edges to level 1, a level between has `d - 1` edges down and one up, a terminal has `d - 1` edges down.
-/

namespace Paper11

open Finset Paper3 PartialForests BlockTreeSpec Charges

/-- The numbers that fix the two forests. -/
structure Par where
  d : ℕ
  three_le : 3 ≤ d
  m : ℕ
  one_le : 1 ≤ m
  a0 : Fin d → ℕ
  a1 : Fin d → ℕ
  g : Fin d → ℕ

namespace Par

variable (p : Par) (i : Bool)

instance : NeZero p.d := ⟨by have := p.three_le; omega⟩

/-- The number `h = d - 1`. -/
abbrev h : ℕ := p.d - 1

/-- The rules of the forest `i` without marks. -/
abbrev spec : TreeSpec p.d := (partialBlockSpec p.d p.three_le p.m p.one_le p.a0 p.a1 p.g i).visTreeSpec

/-- The terminals are the vertices of the last level. -/
abbrev kind : Kind p.d where
  spec := p.spec i
  term := fun l => l.1 = 2 * p.m
  three_le := p.three_le
  card s hs := by
    by_cases ht : s.1.1 = 2 * p.m
    · have h1 := partialVisStar_card_term hs ht
      rw [ite_eq_left ht]
      have h2 := p.three_le
      exact (congrArg (· + 1) h1).trans (by omega)
    · rw [ite_eq_right ht]
      exact partialVisStar_card_nonterm p.three_le hs (lt_of_le_of_ne (Nat.lt_succ_iff.1 s.1.2) ht)

instance : CompactSpace (p.kind i).T := TreeSpec.instCompactFullTree _
instance : SecondCountableTopology (p.kind i).T := TreeSpec.instSecondCountableFullTree _
instance : TotallyDisconnectedSpace (p.kind i).T := TreeSpec.instTotallyDisconnectedFullTree _
instance : T2Space (p.kind i).T := inferInstanceAs (T2Space (TreeSpec.FullTree (p.kind i).spec))

variable {p i}

/-- The star at the root. -/
def rootStar (x : (p.kind i).T) : (p.spec i).StarData := (p.spec i).bareStarAt x.1.1 RWord.nil

/-- The level of the root. -/
def level (x : (p.kind i).T) : Fin (2 * p.m + 1) := Kind.typ x RWord.nil

theorem rootStar_fst (x : (p.kind i).T) : (rootStar x).1 = level x := rfl

theorem rootStar_mem (x : (p.kind i).T) : rootStar x ∈ partialVisStar p.d p.m p.a0 p.a1 p.g i := x.2.1.2.2.2.2 RWord.nil x.2.1.1

theorem mem_terminals {x : (p.kind i).T} : x ∈ (p.kind i).terminals ↔ (level x).1 = 2 * p.m := by
  change none ∈ Kind.slots x RWord.nil ↔ _
  rw [Kind.none_mem_slots]
  exact and_iff_right (Kind.pres_nil x)

variable (p i)

/-- **The cell `(c, z)`** of the terminals: `c` is the chosen absent color and `z` is the last block of the deficit. -/
def cell (c : Fin (p.d + 1)) (z : GBox p.g) : Set (p.kind i).T := termCellT p.three_le p.one_le p.a0 p.a1 p.g i c z

/-- The color `3`, which is number `2` in the count from zero. -/
abbrev three : Fin (p.d + 1) := cThree p.d p.three_le

variable {p i}

theorem mem_cell {c : Fin (p.d + 1)} {z : GBox p.g} {x : (p.kind i).T} :
    x ∈ p.cell i c z ↔ (level x).1 = 2 * p.m ∧ termColor p.d p.three_le (rootStar x) = c ∧ termDeficit (rootStar x) = z := Iff.rfl

theorem isClopen_cell (c : Fin (p.d + 1)) (z : GBox p.g) : IsClopen (p.cell i c z) := isClopen_termCellT _ _ _ _ _ _ _ _

theorem cell_nonempty {c : Fin (p.d + 1)} (hc : c ≠ p.three) (z : GBox p.g) : (p.cell i c z).Nonempty := termCellT_nonempty _ _ _ _ _ _ hc z

theorem cell_subset (c : Fin (p.d + 1)) (z : GBox p.g) : p.cell i c z ⊆ (p.kind i).terminals := fun _ hx => mem_terminals.2 hx.1

/-- The cells are disjoint. -/
theorem cell_disjoint {c c' : Fin (p.d + 1)} {z z' : GBox p.g} (h : (c, z) ≠ (c', z')) : Disjoint (p.cell i c z) (p.cell i c' z') :=
  Set.disjoint_left.2 fun _ h1 h2 => h (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

/-- Every terminal lies in a cell with a color different from `3`. -/
theorem exists_cell {x : (p.kind i).T} (hx : x ∈ (p.kind i).terminals) : ∃ c z, c ≠ p.three ∧ x ∈ p.cell i c z :=
  ⟨_, _, (termColor_spec p.three_le (rootStar_mem x) (mem_terminals.1 hx)).2, mem_terminals.1 hx, rfl, rfl⟩

/-- The color of a cell does not occur at its terminals. -/
theorem color_absent {c : Fin (p.d + 1)} {z : GBox p.g} {x : (p.kind i).T} (hx : x ∈ p.cell i c z) : x ∉ Kind.act c := fun h => by
  have h1 := (termColor_spec p.three_le (rootStar_mem x) hx.1).1
  rw [(mem_cell.1 hx).2.1, missingColors, mem_filter] at h1
  have h2 : ((rootStar x).2 c).isRight = true := by
    change (if (x.1.1 (RWord.nil.neighbor c)).1 = true then _ else _ : Unit ⊕ _).isRight = true
    rw [RWord.neighbor_nil, ite_eq_left (show (x.1.1 (RWord.single c)).1 = true from h)]; rfl
  rw [h1.2] at h2
  exact absurd h2 (by decide)

end Par

end Paper11
