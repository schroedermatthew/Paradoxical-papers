import Mathlib.Data.Set.Finite.List
import Paper7.AutoFinite

/-!
# Paper 7, §§8.2 and 9.1. Words in the original finite discrete alphabet

Replace signed moves by actual letters of the prescribed symmetric set.
Products act from right to left. In particular, both final and approximating
words live in the same finite discrete type with the stated length bound.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {G X I : Type} [Group G] [MulAction G X] {d : ℕ}

/-- Finite words of length at most d, with the discrete topology. -/
def BoundedWord (I : Type) (d : ℕ) := {l : List I // l.length ≤ d}

instance [Finite I] : Finite (BoundedWord I d) := (List.finite_length_le I d).to_subtype

instance : TopologicalSpace (BoundedWord I d) := ⊥
instance : DiscreteTopology (BoundedWord I d) := discreteTopology_bot _

def BoundedWord.letters (w : BoundedWord I d) : List I := w.val

theorem BoundedWord.length_le (w : BoundedWord I d) : w.letters.length ≤ d := w.property

def spell (inv : I → I) : List (Letter I) → List I
  | [] => []
  | (b,i) :: w => spell inv w ++ [if b then i else inv i]

theorem spell_length (inv : I → I) (w : List (Letter I)) :
    (spell inv w).length = w.length := by
  induction w with
  | nil => rfl
  | cons e w ih => obtain ⟨b,i⟩ := e; simp [spell,ih]

theorem spell_correct (s : I → G) (inv : I → I) (hi : ∀ i, s (inv i) = (s i)⁻¹)
    (w : List (Letter I)) (x : X) : ((spell inv w).map s).prod • x = read (moves s) w x := by
  induction w generalizing x with
  | nil => simp [spell,read]
  | cons e w ih =>
    obtain ⟨(_|_),i⟩ := e <;> simp [spell,read,act,hi,mul_smul,ih,moves]

def bounded (d : ℕ) (inv : I → I) (w : List (Letter I)) : BoundedWord I d :=
  ⟨(spell inv w).take d,List.length_take_le _ _⟩

variable [TopologicalSpace X] [MeasurableSpace X]

/-- Literal products, with continuous approximations into the finite set
of bounded words whenever the domain is zero-dimensional. -/
def WordChoice (s : I → G) (d : ℕ) (f : X → X) : Prop :=
  ∃ w : X → BoundedWord I d, BorelChoice w ∧ (∀ x, ((w x).letters.map s).prod • x = f x) ∧
    (ZeroDimensionalSpace X → ∃ v : ℕ → X → BoundedWord I d,
      (∀ n, Continuous (v n)) ∧ ∀ x, Tendsto (fun n => v n x) atTop (nhds (w x)))

variable [Fintype I]

theorem wordChoice_of_regular (s : I → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    {f : X → X} {w : X → List (Letter I)} (hw : Regular w) (hl : ∀ x, (w x).length ≤ d)
    (he : ∀ x, read (moves s) (w x) x = f x) : WordChoice s d f := by
  choose inv hi using hs
  have hb := hw.comp (bounded d inv)
  refine ⟨bounded d inv ∘ w,hb.1,?_,?_⟩
  · intro x
    have h : (spell inv (w x)).length ≤ d := (spell_length inv (w x)).trans_le (hl x)
    change (((spell inv (w x)).take d).map s).prod • x = f x
    rw [List.take_of_length_le h, spell_correct s inv hi, he]
  · intro hz
    obtain ⟨v,hv,he⟩ := hb.2 hz
    exact ⟨v,fun n => (hv n).continuous,
      fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hx => hx.symm)⟩

/-- §9.1. Borel and Baire-one words for both directions. -/
theorem FourStep.word_choices {s : I → G} (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    {F : X ≃ᵐ X} (h : FourStep s F) : WordChoice s 4 F ∧ WordChoice s 4 F.symm := by
  obtain ⟨⟨u,hu,lu,eu⟩,⟨v,hv,lv,ev⟩,_⟩ := h.1
  exact ⟨wordChoice_of_regular s hs hu lu eu,wordChoice_of_regular s hs hv lv ev⟩

def signed (w : Word I) : List (Letter I) :=
  w.1.toList.map (fun i => (true,i)) ++ w.2.toList.map (fun j => (false,j))

omit [Fintype I] in
theorem signed_length (w : Word I) : (signed w).length ≤ 2 := by
  obtain ⟨(_|i),(_|j)⟩ := w <;> simp [signed]

omit [TopologicalSpace X] [MeasurableSpace X] [Fintype I] in
theorem read_signed (g : I → X ≃ X) (w : Word I) (x : X) :
    read g (signed w) x = eval g w x := by
  obtain ⟨(_|i),(_|j)⟩ := w <;> rfl

omit [Fintype I] in
/-- §8.2. Match each point by a literal word of length at most two. -/
theorem pairing_word_choice {S : Finset G} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {w : X → Word S} (hw : SquareMatching S w) :
    WordChoice (fun i : S => i.val) 2 (fun x => eval (moves Subtype.val) (w x) x) := by
  obtain ⟨hb,_,_,_,_,hz⟩ := hw
  have h : Regular w := ⟨hb,hz⟩
  exact wordChoice_of_regular _ (fun i => ⟨⟨i.val⁻¹,hs _ i.property⟩,rfl⟩)
    (h.comp signed) (fun x => signed_length (w x)) (fun x => read_signed _ (w x) x)

end Paper7.Auto

