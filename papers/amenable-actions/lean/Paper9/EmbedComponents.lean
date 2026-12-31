import Paper9.EmbedThicken

/-! §8.2. The exact clopen component input from Theorem 22.
Reachable displacements are computed by finite iteration. The
component cardinal bound forces the iteration to stabilize. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {Q Y : Type} [Group Q] [MulAction Q Y]

inductive Path (A : Finset Q) (V : Set Y) (x : Y) : Y → Prop
  | start : x ∈ V → Path A V x x
  | step {y : Y} (p : Path A V x y) (g : Q) (hg : g ∈ A)
      (h : g • y ∈ V) : Path A V x (g • y)

def Dimension (Q Y : Type) [Group Q] [TopologicalSpace Y] [MulAction Q Y] (b : ℕ) :=
  ∀ A : Finset Q, (∀ g ∈ A, g⁻¹ ∈ A) → ∃ V : Fin b → Set Y,
    (∀ i, IsClopen (V i)) ∧ (∀ y, ∃ i, y ∈ V i) ∧
    ∃ c : ℕ, ∀ i x, ∃ F : Finset Y, F.card ≤ c ∧ ∀ y, Path A (V i) x y → y ∈ F

namespace Path
variable {A : Finset Q} {V : Set Y} {x y z : Y}

theorem left (p : Path A V x y) : x ∈ V := by
  induction p with
  | start h => exact h
  | step _ _ _ _ ih => exact ih

theorem right (p : Path A V x y) : y ∈ V := by cases p <;> assumption

theorem trans (p : Path A V x y) (q : Path A V y z) : Path A V x z := by
  induction q with
  | start => exact p
  | step _ g hg h ih => exact ih.step g hg h

theorem sym (p : Path A V x y) (a : ∀ g ∈ A, g⁻¹ ∈ A) : Path A V y x := by
  induction p with
  | start h => exact Path.start h
  | @step u p g hg h ih =>
    have q : Path A V (g • u) u := by
      have q := (Path.start (A := A) h).step g⁻¹ (a _ hg)
        (by rw [inv_smul_smul]; exact p.right)
      rwa [inv_smul_smul] at q
    exact q.trans ih

variable (A V x)

def grow (F : Finset Q) : Finset Q :=
  F ∪ (A*F).filter fun g => g • x ∈ V

def moves : ℕ → Finset Q
  | 0 => if x ∈ V then {1} else ∅
  | n+1 => grow A V x (moves n)

theorem sound (n : ℕ) : ∀ g ∈ moves A V x n, Path A V x (g • x) := by
  induction n with
  | zero =>
    intro g hg
    rw [moves] at hg
    split at hg
    · rw [mem_singleton.mp hg,one_smul]
      exact Path.start (by assumption)
    exact (notMem_empty _ hg).elim
  | succ n ih =>
    intro g hg
    rcases mem_union.mp hg with e|e
    · exact ih g e
    obtain ⟨m,h⟩ := mem_filter.mp e
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp m
    rw [mul_smul] at h ⊢
    exact (ih _ hv).step u hu h

theorem stable {c : ℕ} (free : Function.Injective (fun g : Q => g • x))
    (bd : ∃ F : Finset Y, F.card ≤ c ∧ ∀ y, Path A V x y → y ∈ F) :
    grow A V x (moves A V x c) = moves A V x c := by
  obtain ⟨F,hf,h⟩ := bd
  have le (n : ℕ) : (moves A V x n).card ≤ c :=
    (card_le_card_of_injOn (t := F) (fun g : Q => g • x)
      (fun g hg => h _ (sound A V x n g hg)) free.injOn).trans hf
  by_contra hn
  have diff (i : ℕ) (hi : i ≤ c) : moves A V x (i+1) ≠ moves A V x i := by
    intro e
    have eq (k : ℕ) (hk : i ≤ k) : moves A V x (k+1) = moves A V x k := by
      induction hk with
      | refl => exact e
      | step _ ih => rw [moves,ih]; exact ih
    exact hn (eq c hi)
  have lower (i : ℕ) (hi : i ≤ c+1) : i ≤ (moves A V x i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have sub : moves A V x i ⊆ moves A V x (i+1) := fun _ e => mem_union_left _ e
      have lt := card_lt_card ⟨sub,fun e => diff i (by omega) (Subset.antisymm e sub)⟩
      exact lt_of_le_of_lt (ih (by omega)) lt
  exact Nat.not_succ_le_self _ ((lower _ le_rfl).trans (le _))

theorem complete (n : ℕ) (h : grow A V x (moves A V x n) = moves A V x n)
    (p : Path A V x y) : ∃ g ∈ moves A V x n, g • x = y := by
  induction p with
  | start hx =>
    have e : 1 ∈ moves A V x n := by
      clear h
      induction n with
      | zero => simp [moves,hx]
      | succ _ ih => exact mem_union_left _ ih
    exact ⟨_,e,one_smul ..⟩
  | step p g hg e ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    refine ⟨g*v,?_,mul_smul ..⟩
    rw [← h]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_mul.mpr ⟨_,hg,_,hv,rfl⟩,
      by rw [mul_smul]; exact e⟩)

end Path
end Paper9.Embed
