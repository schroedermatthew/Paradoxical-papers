import Mathlib.Data.Set.Finite.List
import Paper7.OrderFactorial

/-! # Paper 7, §§8.4 and 9.3. Borel choices of the short words

In a symmetric alphabet the first word satisfying a bounded search can be
chosen Borelly. This turns the row permutations into finite equidecompositions
and records explicit word bounds for the lists and the cycles.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Ordering
open Pairing

variable {G X J : Type} [Group G] [MulAction G X] [MeasurableSpace X]
    {s : J → G} {n k : ℕ}

/-- A finite-move map together with the uniform word-length bound. -/
def ByWords (s : J → G) (n : ℕ) (f : X → X) : Prop :=
  ∃ w : X → List J, (range w).Finite ∧ BorelChoice w ∧
    ∀ x, (w x).length ≤ n ∧ ((w x).map s).prod • x = f x

variable [Finite J] [MeasurableEq X]

/-- Search in the finite set of words of at most n letters. The default
word is empty, so the enumeration works for an empty alphabet too. -/
theorem by_words (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (f : X → X) (hf : Measurable f) (h : ∀ x, Steps (Generator s) n x (f x)) :
    ByWords s n f := by
  let A := {l : List J | l.length ≤ n}
  have ha : A.Finite := List.finite_length_le J n
  let _ := ha.fintype
  let m := Fintype.card A
  let e : A ≃ Fin m := Fintype.equivFin A
  let read := fun i : ℕ => if hi : i < m then (e.symm ⟨i,hi⟩).val else []
  have small (i) : (read i).length ≤ n := by
    unfold read
    split
    · exact (e.symm _).property
    · simp
  let P := fun x i => ((read i).map s).prod • x = f x
  have hit (x) : ∃ i, P x i := by
    obtain ⟨l,hl,he⟩ := steps_word s hs (h x)
    let a : A := ⟨l,hl⟩
    have eq : read (e a).val = l := by simp [read,(e a).isLt,a]
    exact ⟨(e a).val,by unfold P; rw [eq,he]⟩
  have find : BorelChoice (fun x => Nat.find (hit x)) := by
    have hm := measurable_find hit (fun i => measurableSet_eq_fun (hg _) hf)
    exact fun i => hm (measurableSet_singleton i)
  exact ⟨fun x => read (Nat.find (hit x)),ha.subset (by rintro _ ⟨x,rfl⟩; exact small _),
    find.comp read,fun x => ⟨small _,Nat.find_spec (hit x)⟩⟩

/-- The position classes are pairwise equivalent by finitely many moves.
The map is a Borel permutation of the whole space restricting to the
specified bijection on the two classes. -/
theorem Rows.exchange_words (L : Rows X k) (h : Diameter (Generator s) n L)
    (hs : ∀ i, ∃ j, s j = (s i)⁻¹) (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (i j : Fin k) :
    ∃ σ : X ≃ᵐ X, ByWords s n σ ∧ Set.BijOn σ {x | L.pos x = i} {x | L.pos x = j} := by
  obtain ⟨σ,hσ,hij⟩ := L.exchange h i j
  exact ⟨σ,by_words hs hg _ σ.measurable hσ,hij⟩

/-- All lengths and compatible position classes in §8.4. -/
def PositionDivisions (s : J → G) (X : Type) [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ C : Compatible (Generator s (X := X)), ∀ k hk, ∃ d, ∀ i j : Fin k,
    ∃ σ : X ≃ᵐ X, ByWords s d σ ∧
      Set.BijOn σ {x | (C.lists k hk).pos x = i} {x | (C.lists k hk).pos x = j}

theorem Compatible.position_divisions (C : Compatible (Generator s (X := X)))
    (hs : ∀ i, ∃ j, s j = (s i)⁻¹) (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    PositionDivisions s X := by
  refine ⟨C,fun k hk => ?_⟩
  obtain ⟨d,h⟩ := C.diameter k hk
  exact ⟨d,(C.lists k hk).exchange_words h hs hg⟩

/-- The two numerical bounds with measurable word witnesses. For the lists,
the last point is sent to itself, outside the domain of the successor. -/
theorem Divisions.words (h : Divisions (Generator s (X := X)))
    (hs : ∀ i, ∃ j, s j = (s i)⁻¹) (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (n : ℕ) :
    (∃ L : Lists.Block (Steps (Generator s (X := X)) 6) n, ByWords s 6 L.next) ∧
    (∃ σ : X ≃ᵐ X, ByWords s 10 σ ∧ ∀ x, minimalPeriod (⇑σ) x = n+2) := by
  obtain ⟨⟨L,hL⟩,⟨σ,hper,hσ⟩,_⟩ := h (n+2) (by omega)
  refine ⟨⟨hL.block,by_words hs hg _ hL.block.borel ?_⟩,⟨σ,by_words hs hg _ σ.measurable hσ,hper⟩⟩
  intro x
  by_cases h' : (L.pos x).val + 1 < n+2
  · exact hL.block.step x h'
  change Steps _ 6 x (L.row x (Short.advance (L.pos x)))
  rw [Short.advance,dite_eq_right h',L.self]
  exact (Steps.stay _).weaken (by decide)

section Action

variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [BorelSpace X] [ContinuousConstSMul G X]

/-- Theorem B(c), finite list and cycle conclusions in the prescribed
symmetric generating set, together with the compatible divisions in §8.4. -/
theorem theoremB_c_words (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G X) :
    PositionDivisions s X ∧ ∀ n,
      (∃ L : Lists.Block (Steps (Generator s (X := X)) 6) n, ByWords s 6 L.next) ∧
      (∃ σ : X ≃ᵐ X, ByWords s 10 σ ∧ ∀ x, minimalPeriod (⇑σ) x = n+2) := by
  let _ := Fintype.ofFinite J
  have hg (g : G) : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  obtain ⟨C⟩ := compatible_divisions s hgen no
  exact ⟨C.position_divisions hs hg,(theoremB_c_lists s hgen no).words hs hg⟩

omit [Finite J] in
/-- One finite symmetric set of moves for all lengths, without generation. -/
theorem theoremB_c_finite_words (no : ¬ Flow.HasProbability G X) :
    ∃ (m : ℕ) (s : Fin m × Bool → G), (∀ i, ∃ j, s j = (s i)⁻¹) ∧
      PositionDivisions s X ∧ ∀ n,
      (∃ L : Lists.Block (Steps (Generator s (X := X)) 6) n, ByWords s 6 L.next) ∧
      (∃ σ : X ≃ᵐ X, ByWords s 10 σ ∧ ∀ x, minimalPeriod (⇑σ) x = n+2) := by
  have hg (g : G) : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  obtain ⟨_,h⟩ := Flow.surplus_packs no
  obtain ⟨m,s,F,hs,hr,hf⟩ := forest_finite_moves hg h
  exact ⟨m,s,hs,(Ladder.result F hr hf).position_divisions hs hg,(F.divisions hf).words hs hg⟩

end Action
end Paper7.Ordering
