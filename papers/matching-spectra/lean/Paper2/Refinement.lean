import Mathlib.Algebra.BigOperators.Fin
import Paper2.Cone

/-!
# Refinement computations for Sections 10.1, 10.2 and 10.4

The computations are uniform in the cone and additive embedding.
BoxEmbedding supplies both for the truncated cone.
-/

namespace Paper2

/-- The algebraic preorder need not be antisymmetric. -/
def Below {Q : Type*} [Add Q] (a b : Q) : Prop := ∃ c, a + c = b

/-- Simplicity with respect to the algebraic preorder. -/
def SimpleCone (Q : Type*) [AddCommMonoid Q] : Prop :=
  ∀ a : Q, a ≠ 0 → ∀ b : Q, ∃ n : ℕ, 0 < n ∧ Below b (n • a)

/-- Divisibility by each positive integer. -/
def DivisibleCone (Q : Type*) [AddCommMonoid Q] : Prop :=
  ∀ a : Q, ∀ n : ℕ, 0 < n → ∃ b : Q, n • b = a

/-- The finite-list form of refinement. -/
def Refines (Q : Type*) [AddCommMonoid Q] : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → Q) (b : J → Q),
    ∑ i, a i = ∑ j, b j →
      ∃ M : I → J → Q, (∀ i, ∑ j, M i j = a i) ∧ ∀ j, ∑ i, M i j = b j

variable {Q : Type*} [AddCommMonoid Q]

theorem Below.trans {a b c : Q} (h : Below a b) (k : Below b c) : Below a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := k
  exact ⟨x + y, (add_assoc _ _ _).symm⟩

theorem below_sum {I : Type*} [Fintype I] (f : I → Q) (i : I) : Below (f i) (∑ j, f j) := by
  classical
  exact ⟨_, Finset.add_sum_erase _ _ (Finset.mem_univ i)⟩

/-- A leftover of value a can be partitioned into parts below the reference
value b. The list allows empty parts. -/
theorem split_below (hs : SimpleCone Q) (hr : Refines Q) (a b : Q) (hb : b ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ p : Fin n → Q, (∑ i, p i) = a ∧ ∀ i, Below (p i) b := by
  obtain ⟨n, hn, x, hx⟩ := hs b hb a
  let rows : Fin 2 → Q := ![a, x]
  obtain ⟨M, h₁, h₂⟩ := hr rows (fun _ : Fin n => b) (by simp [rows, Fin.sum_univ_two, hx])
  refine ⟨n, hn, M 0, h₁ 0, fun i => ?_⟩
  have h := below_sum (fun j => M j i) 0
  rwa [h₂ i] at h

theorem common_part (hs : SimpleCone Q) (hr : Refines Q) (a b : Q) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : Q, c ≠ 0 ∧ Below c a ∧ Below c b := by
  obtain ⟨n, _, p, hp, hb'⟩ := split_below hs hr a b hb
  have h : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact ha (by rw [← hp]; simp [h])
  obtain ⟨i, hi⟩ := h
  exact ⟨p i, hi, hp ▸ below_sum p i, hb' i⟩

/-- The common nonzero value reserved in every tower column in Lemma 7. -/
theorem common_reserve {I : Type*} [Finite I] [Nonempty I] (hs : SimpleCone Q)
    (hr : Refines Q) (a : I → Q) (ha : ∀ i, a i ≠ 0) :
    ∃ c : Q, c ≠ 0 ∧ ∀ i, Below c (a i) := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ S : Finset I, ∃ c : Q, c ≠ 0 ∧ ∀ i ∈ S, Below c (a i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨a i, ha i, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨b, hb, hbc, hbi⟩ := common_part hs hr c (a i) hc (ha i)
    refine ⟨b, hb, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hbi
    · exact hbc.trans (h _ hj)

/-- Dividing a nonzero value into n equal parts cannot give value zero. -/
theorem equal_parts (hdiv : ∀ a : Q, ∀ n : ℕ, 0 < n → ∃ b : Q, n • b = a)
    {a : Q} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ b : Q, b ≠ 0 ∧ (∑ _ : Fin n, b) = a := by
  obtain ⟨b, hb⟩ := hdiv a n hn
  refine ⟨b, ?_, by simpa using hb⟩
  rintro rfl
  exact ha (by simpa using hb.symm)

/-- The t input slots, t ordinary outputs and one extra sheet of Section 10.4.
Any additive map into the refinement cone suffices to construct the matrix.
Injectivity is needed separately for the word obstruction. -/
theorem block_matrix {d t : ℕ} [NeZero d] (hr : Refines Q)
    (ι : BoxCone t d →+ Q) (j : Fin d) :
    ∃ M : Fin t → Option (Fin t) → Q,
      (∀ r, ∑ c, M r c = ι (BoxCone.atom t j)) ∧
      (∀ c, ∑ r, M r (some c) = ι (BoxCone.atom t j)) ∧
      ∑ r, M r none = ι (BoxCone.total t d) := by
  let a := ι (BoxCone.atom t j)
  let u := ι (BoxCone.total t d)
  let b : Option (Fin t) → Q := fun c => c.elim u (fun _ => a)
  have he : t • a + u = t • a := by
    simpa only [map_add, map_nsmul] using congrArg ι (BoxCone.atom_absorbs t j)
  obtain ⟨M, hrow, hcol⟩ := hr (fun _ : Fin t => a) b (by
    rw [Fintype.sum_option]
    change (∑ _ : Fin t, a) = u + ∑ _ : Fin t, a
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_comm u] using he.symm)
  exact ⟨M, hrow, fun c => hcol (some c), hcol none⟩

end Paper2
