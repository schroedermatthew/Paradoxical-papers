import Mathlib.Data.List.Chain
import Mathlib.Topology.Defs.Filter

/-!
# Paper 3, §3.2 & Appendix A.1–A.2: Unified marked rooted tree spaces (`BareTree` and `FullTree`)

Constructs the compact metrizable zero-dimensional spaces of marked rooted trees from any
local specification `TreeSpec d`:
- Reduced words `RWord Col` with left-step involution `step c`, right-neighbor involution
  `neighbor c`, exact commutation `step c₁ (neighbor w c₂) = neighbor (step c₁ w) c₂`,
  edge-word selector `edgeWord w c`, and shift-invariant tree distance `RWord.dist`.
- `BareTree spec` (Appendix A's `𝒯`): rooted trees with vertex types, edge marks, and 1 free bit.
- `FullTree spec` (§3.2): rooted trees with vertex types, edge marks, countably many free bits
  `ℕ → Bool`, and proper `j`-distance markings for every `j ≥ 1`.
- Proves `IsCantor (FullTree spec)`, builds the `ColorGraph (FullTree spec) Col`, proves it
  is a forest (`IsForest`), proves regularity when all allowed stars have degree `d`,
  proves finite-ball extension (`extend_ball`), and defines bit-forcing `forceBit`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Reduced words over a finite color alphabet -/

section RWord

variable {Col : Type*} [DecidableEq Col]

/-- A reduced word over `Col`: a list with no adjacent equal colors. -/
abbrev RWord (Col : Type*) := {w : List Col // w.IsChain (· ≠ ·)}

namespace RWord

def nil : RWord Col := ⟨[], by simp⟩

def single (c : Col) : RWord Col := ⟨[c], by simp⟩

/-- Left-step operation (rerooting at color `c`): prepends `c` or cancels a leading `c`. -/
def stepList (c : Col) : List Col → List Col
  | [] => [c]
  | a :: rest => if c = a then rest else c :: a :: rest

theorem stepList_isChain (c : Col) : ∀ {l : List Col}, l.IsChain (· ≠ ·) → (stepList c l).IsChain (· ≠ ·)
  | [], _ => by simp [stepList]
  | [a], _ => by
    simp only [stepList]
    split_ifs with h <;> simp [h]
  | a :: b :: rest, h => by
    simp only [stepList]
    split_ifs with hca
    · exact (List.isChain_cons_cons.mp h).2
    · exact List.isChain_cons_cons.mpr ⟨hca, h⟩

theorem stepList_invol (c : Col) : ∀ {l : List Col}, l.IsChain (· ≠ ·) → stepList c (stepList c l) = l
  | [], _ => by simp [stepList]
  | [a], _ => by
    simp only [stepList]
    split_ifs with h
    · subst h; simp
    · simp
  | a :: b :: rest, h => by
    simp only [stepList]
    split_ifs with hca
    · subst hca
      have hne : c ≠ b := (List.isChain_cons_cons.mp h).1
      simp [hne]
    · simp

/-- Left-step involution `step c : RWord Col → RWord Col`. -/
def step (c : Col) (w : RWord Col) : RWord Col :=
  ⟨stepList c w.1, stepList_isChain c w.2⟩

@[simp] theorem step_invol (c : Col) (w : RWord Col) : (w.step c).step c = w :=
  Subtype.ext (stepList_invol c w.2)

@[simp] theorem step_nil (c : Col) : (nil : RWord Col).step c = single c := rfl

@[simp] theorem step_single_self (c : Col) : (single c).step c = nil := by
  ext; simp [step, single, nil, stepList]

theorem step_injective (c : Col) : Function.Injective (step (Col := Col) c) :=
  Function.LeftInverse.injective (step_invol c)

/-- Right-neighbor operation (moving from vertex `w` across incident edge `c`). -/
def neighborList (l : List Col) (c : Col) : List Col :=
  (stepList c l.reverse).reverse

omit [DecidableEq Col] in
theorem reverse_isChain {l : List Col} (h : l.IsChain (· ≠ ·)) : l.reverse.IsChain (· ≠ ·) := by
  rw [List.isChain_reverse]
  exact h.imp fun _ _ hne => hne.symm

theorem neighborList_isChain {l : List Col} (h : l.IsChain (· ≠ ·)) (c : Col) :
    (neighborList l c).IsChain (· ≠ ·) :=
  reverse_isChain (stepList_isChain c (reverse_isChain h))

theorem neighborList_invol {l : List Col} (h : l.IsChain (· ≠ ·)) (c : Col) :
    neighborList (neighborList l c) c = l := by
  simp only [neighborList, List.reverse_reverse]
  rw [stepList_invol c (reverse_isChain h), List.reverse_reverse]

/-- Right-neighbor involution `neighbor w c : RWord Col`. -/
def neighbor (w : RWord Col) (c : Col) : RWord Col :=
  ⟨neighborList w.1 c, neighborList_isChain w.2 c⟩

@[simp] theorem neighbor_invol (w : RWord Col) (c : Col) : (w.neighbor c).neighbor c = w :=
  Subtype.ext (neighborList_invol w.2 c)

@[simp] theorem neighbor_nil (c : Col) : (nil : RWord Col).neighbor c = single c := rfl

/-- Universal commutation of left `step c₁` and right `neighbor · c₂` on reduced words! -/
theorem stepList_neighborList_comm (c₁ c₂ : Col) :
    ∀ {l : List Col}, l.IsChain (· ≠ ·) →
      stepList c₁ (neighborList l c₂) = neighborList (stepList c₁ l) c₂ := by
  intro l hl
  match l with
  | [] =>
    simp only [neighborList, List.reverse_nil, stepList, List.reverse_singleton]
    by_cases h : c₁ = c₂
    · simp [h]
    · simp [h, Ne.symm h]
  | [a] =>
    simp only [neighborList, List.reverse_singleton, stepList]
    by_cases h1 : c₁ = a <;> by_cases h2 : c₂ = a
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  | a :: b :: rest =>
    -- Length ≥ 2: `stepList c₁` touches only the head and `neighborList · c₂` touches only the last element.
    have hne_ab : a ≠ b := (List.isChain_cons_cons.mp hl).1
    have hrest : (b :: rest).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hl).2
    have hrev : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
    have hnonempty : (b :: rest).reverse ≠ [] := by simp
    obtain ⟨last, tail, htail⟩ := List.exists_cons_of_ne_nil hnonempty
    have hrev_eq : (a :: b :: rest).reverse = last :: (tail ++ [a]) := by
      rw [hrev, htail]; rfl
    -- Compute `neighborList (a :: b :: rest) c₂`
    have hnb_full : neighborList (a :: b :: rest) c₂ = a :: neighborList (b :: rest) c₂ := by
      simp only [neighborList, hrev_eq, htail, stepList]
      split_ifs <;> simp
    by_cases hca : c₁ = a
    · subst hca
      rw [hnb_full]
      simp only [stepList, ↓reduceIte]
    · rw [hnb_full]
      have hnb_ext : neighborList (c₁ :: a :: b :: rest) c₂ = c₁ :: a :: neighborList (b :: rest) c₂ := by
        have hrev2 : (c₁ :: a :: b :: rest).reverse = last :: (tail ++ [a, c₁]) := by
          calc (c₁ :: a :: b :: rest).reverse
              = (a :: b :: rest).reverse ++ [c₁] := by simp
            _ = (last :: (tail ++ [a])) ++ [c₁] := by rw [hrev_eq]
            _ = last :: (tail ++ [a, c₁]) := by simp [List.append_assoc]
        simp only [neighborList, hrev2, htail, stepList]
        split_ifs <;> simp
      simp only [stepList, ite_eq_right hca, hnb_ext]

@[simp] theorem step_neighbor_comm (c₁ c₂ : Col) (w : RWord Col) :
    (w.neighbor c₂).step c₁ = (w.step c₁).neighbor c₂ :=
  Subtype.ext (stepList_neighborList_comm c₁ c₂ w.2)

/-- Parent of a word (`dropLast`), dropping the final color. -/
def parent (w : RWord Col) : RWord Col :=
  ⟨w.1.dropLast, by
    obtain ⟨t, ht⟩ := List.dropLast_prefix w.1
    have hw2 := w.2
    rw [← ht] at hw2
    exact (List.isChain_append.mp hw2).1⟩

omit [DecidableEq Col] in
theorem parent_length (w : RWord Col) : w.parent.1.length = w.1.length - 1 := by
  simp [parent]

theorem neighbor_length_cases (w : RWord Col) (c : Col) :
    (w.neighbor c).1.length = w.1.length + 1 ∨
    (w.neighbor c = w.parent ∧ w.1.length = (w.neighbor c).1.length + 1) := by
  cases hrev : w.1.reverse with
  | nil =>
    have hw : w.1 = [] := List.reverse_eq_nil_iff.mp hrev
    left
    simp [neighbor, neighborList, hw, stepList]
  | cons a tail =>
    by_cases hca : c = a
    · right
      have hw : w.1 = tail.reverse ++ [a] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hnb : (w.neighbor c).1 = tail.reverse := by
        simp [neighbor, neighborList, hrev, stepList, hca]
      have hpar : w.parent.1 = tail.reverse := by
        simp [parent, hw]
      exact ⟨Subtype.ext (hnb.trans hpar.symm), by simp [hw, hnb]⟩
    · left
      have hw : w.1 = tail.reverse ++ [a] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hnb : (w.neighbor c).1 = tail.reverse ++ [a, c] := by
        simp [neighbor, neighborList, hrev, stepList, hca]
      simp [hw, hnb]

theorem neighbor_ne_self (w : RWord Col) (c : Col) : w.neighbor c ≠ w := by
  intro h
  have hl := congrArg (fun u : RWord Col => u.1.length) h
  rcases neighbor_length_cases w c with h1 | ⟨_, h2⟩ <;> omega

/-- The deeper endpoint of the edge `{w, w.neighbor c}`: uniquely identifies the undirected edge
(and is always nonempty). -/
def edgeWord (w : RWord Col) (c : Col) : RWord Col :=
  if w.1.length < (w.neighbor c).1.length then w.neighbor c else w

theorem edgeWord_ne_nil (w : RWord Col) (c : Col) : w.edgeWord c ≠ nil := by
  simp only [edgeWord]
  rcases neighbor_length_cases w c with h1 | ⟨_, h2⟩
  · have hlt : w.1.length < (w.neighbor c).1.length := by omega
    rw [ite_eq_left hlt]
    intro h
    have hl := congrArg (fun u : RWord Col => u.1.length) h
    change (w.neighbor c).1.length = 0 at hl; omega
  · have hnot : ¬ w.1.length < (w.neighbor c).1.length := by omega
    rw [ite_eq_right hnot]
    intro h
    have hl := congrArg (fun u : RWord Col => u.1.length) h
    change w.1.length = 0 at hl; omega

theorem edgeWord_symm (w : RWord Col) (c : Col) : (w.neighbor c).edgeWord c = w.edgeWord c := by
  simp only [edgeWord, neighbor_invol]
  rcases neighbor_length_cases w c with h1 | ⟨_, h2⟩
  · have hlt : w.1.length < (w.neighbor c).1.length := by omega
    have hnot : ¬ (w.neighbor c).1.length < w.1.length := by omega
    simp [hlt, hnot]
  · have hlt : (w.neighbor c).1.length < w.1.length := by omega
    have hnot : ¬ w.1.length < (w.neighbor c).1.length := by omega
    simp [hlt, hnot]

/-- Rerooting an edge-mark assignment across color `c`. -/
def rerootEdge {E : Type*} (dE : E) (c : Col) (f : RWord Col → E) (w : RWord Col) : E :=
  if w = nil then dE else if w = single c then f (single c) else f (w.step c)

theorem rerootEdge_invol {E : Type*} (dE : E) (c : Col) {f : RWord Col → E} (hf : f nil = dE) :
    rerootEdge dE c (rerootEdge dE c f) = f := by
  funext w
  by_cases h0 : w = nil
  · subst h0; simp [rerootEdge, hf]
  · by_cases h1 : w = single c
    · subst h1
      have hne : single c ≠ (nil : RWord Col) := by
        intro h; have := congrArg (fun u : RWord Col => u.1.length) h; simp [single, nil] at this
      simp [rerootEdge, hne]
    · have hs0 : w.step c ≠ nil := fun h => h1 (by have := congrArg (step c) h; simpa using this)
      have hs1 : w.step c ≠ single c := fun h => h0 (by have := congrArg (step c) h; simpa using this)
      simp [rerootEdge, h0, h1, hs0, hs1]

/-- Key invariance lemma: the mark of edge `{w, w.neighbor c₂}` in the tree rerooted across `c₁`
equals the mark of edge `{w.step c₁, (w.step c₁).neighbor c₂}` in the original tree! -/
theorem rerootEdge_edgeWord {E : Type*} (dE : E) (c₁ c₂ : Col) (f : RWord Col → E) (w : RWord Col) :
    rerootEdge dE c₁ f (w.edgeWord c₂) = f ((w.step c₁).edgeWord c₂) := by
  have hne0 : w.edgeWord c₂ ≠ nil := edgeWord_ne_nil w c₂
  simp only [rerootEdge, ite_eq_right hne0]
  by_cases hsc : w.edgeWord c₂ = single c₁
  · rw [ite_eq_left hsc]
    -- The undirected edge `{w, w.neighbor c₂}` has deeper endpoint `[c₁]`, so it must be `{[], [c₁]}` with `c₂ = c₁`.
    have hpair : (w = nil ∧ c₂ = c₁) ∨ (w = single c₁ ∧ c₂ = c₁) := by
      simp only [edgeWord] at hsc
      rcases neighbor_length_cases w c₂ with h1 | ⟨hpar, h2⟩
      · have hlt : w.1.length < (w.neighbor c₂).1.length := by omega
        rw [ite_eq_left hlt] at hsc
        have hlen0 : w.1.length = 0 := by
          have := congrArg (fun u : RWord Col => u.1.length) hsc
          simp [single] at this; omega
        have hw0 : w = nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen0)
        subst hw0
        simp only [neighbor_nil] at hsc
        have hc : c₂ = c₁ := List.singleton_inj.mp (congrArg Subtype.val hsc)
        exact Or.inl ⟨rfl, hc⟩
      · have hnot : ¬ w.1.length < (w.neighbor c₂).1.length := by omega
        rw [ite_eq_right hnot] at hsc
        subst hsc
        have hlen0 : ((single c₁).neighbor c₂).1.length = 0 := by
          change 1 = ((single c₁).neighbor c₂).1.length + 1 at h2; omega
        have hnb0 : (single c₁).neighbor c₂ = nil :=
          Subtype.ext (List.eq_nil_of_length_eq_zero hlen0)
        have hc : c₂ = c₁ := by
          have := congrArg (fun u : RWord Col => u.neighbor c₂) hnb0
          simp only [neighbor_invol, neighbor_nil] at this
          exact (List.singleton_inj.mp (congrArg Subtype.val this)).symm
        exact Or.inr ⟨rfl, hc⟩
    rcases hpair with ⟨hw, hc⟩ | ⟨hw, hc⟩
    · subst hw; subst hc
      have h1 : ((nil : RWord Col).step c₂).edgeWord c₂ = single c₂ := by
        simp [edgeWord, single, nil, neighbor, neighborList, step, stepList]
      rw [h1]
    · subst hw; subst hc
      have h1 : ((single c₂).step c₂).edgeWord c₂ = single c₂ := by
        simp [edgeWord, single, neighbor, neighborList, step, stepList]
      rw [h1]
  · rw [ite_eq_right hsc]
    -- Neither endpoint is `{[], [c₁]}`, so `step c₁` preserves which of `{w, w.neighbor c₂}` is deeper!
    suffices hEq : (w.edgeWord c₂).step c₁ = (w.step c₁).edgeWord c₂ by rw [hEq]
    -- Check `length` of `step c₁ u`: it is `u.length - 1` if `u` starts with `c₁`, else `u.length + 1`.
    have hstep_edge : ∀ u : RWord Col, u ≠ nil → u ≠ single c₁ →
        (u.parent).step c₁ = (u.step c₁).parent ∧
        (u.step c₁).1.length = ((u.parent).step c₁).1.length + 1 := by
      intro u hu0 hu1
      match hu : u.1 with
      | [] => exact (hu0 (Subtype.ext hu)).elim
      | [a] =>
        have ha : a ≠ c₁ := fun h => hu1 (Subtype.ext (by simp [hu, single, h]))
        have h1 : (u.parent).1 = [] := by simp [parent, hu]
        have h2 : ((u.parent).step c₁).1 = [c₁] := by simp [step, h1, stepList]
        have h3 : (u.step c₁).1 = [c₁, a] := by simp [step, hu, stepList, Ne.symm ha]
        have h4 : (u.step c₁).parent.1 = [c₁] := by simp [parent, h3]
        exact ⟨Subtype.ext (h2.trans h4.symm), by simp [h2, h3]⟩
      | a :: b :: rest =>
        have hpar : u.parent.1 = a :: (b :: rest).dropLast := by
          simp [parent, hu]
        by_cases hca : c₁ = a
        · subst a
          have h1 : (u.step c₁).1 = b :: rest := by simp [step, hu, stepList]
          have h2 : ((u.parent).step c₁).1 = (b :: rest).dropLast := by
            simp [step, hpar, stepList]
          have h3 : (u.step c₁).parent.1 = (b :: rest).dropLast := by simp [parent, h1]
          exact ⟨Subtype.ext (h2.trans h3.symm), by simp [h1, h2]⟩
        · have h1 : (u.step c₁).1 = c₁ :: a :: b :: rest := by simp [step, hu, stepList, hca]
          have h2 : ((u.parent).step c₁).1 = c₁ :: a :: (b :: rest).dropLast := by
            simp [step, hpar, stepList, hca]
          have hpar1 : (u.step c₁).parent.1 = c₁ :: a :: (b :: rest).dropLast := by
            simp [parent, h1]
          exact ⟨Subtype.ext (h2.trans hpar1.symm), by simp [h1, h2]⟩
    simp only [edgeWord] at hsc ⊢
    rcases neighbor_length_cases w c₂ with h1 | ⟨hpar, h2⟩
    · have hlt : w.1.length < (w.neighbor c₂).1.length := by omega
      rw [ite_eq_left hlt] at hsc ⊢
      have hu0 : w.neighbor c₂ ≠ nil := by
        intro h; have hl := congrArg (fun u : RWord Col => u.1.length) h
        change (w.neighbor c₂).1.length = 0 at hl; omega
      have hpar_nb : (w.neighbor c₂).parent = w := by
        rcases neighbor_length_cases (w.neighbor c₂) c₂ with h' | ⟨hpar', _⟩
        · rw [neighbor_invol] at h'; omega
        · rw [neighbor_invol] at hpar'; exact hpar'.symm
      have ⟨_, hlen⟩ := hstep_edge (w.neighbor c₂) hu0 hsc
      rw [hpar_nb, step_neighbor_comm] at hlen
      have hlt' : (w.step c₁).1.length < ((w.step c₁).neighbor c₂).1.length := by omega
      rw [ite_eq_left hlt', step_neighbor_comm]
    · have hnot : ¬ w.1.length < (w.neighbor c₂).1.length := by omega
      rw [ite_eq_right hnot] at hsc ⊢
      have hu0 : w ≠ nil := by
        intro h; have hl := congrArg (fun u : RWord Col => u.1.length) h
        change w.1.length = 0 at hl; omega
      have ⟨_, hlen⟩ := hstep_edge w hu0 hsc
      rw [← hpar, step_neighbor_comm] at hlen
      have hnot' : ¬ (w.step c₁).1.length < ((w.step c₁).neighbor c₂).1.length := by omega
      rw [ite_eq_right hnot']


end RWord
end RWord
end Paper3
