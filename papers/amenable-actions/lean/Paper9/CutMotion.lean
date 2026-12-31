import Paper9.CutShortCombine
import Paper9.CutShortLift
import Paper9.CutShortThree
import Paper9.CutTheorems

/-! §3.1, the word length assertion after Theorem A. Only the
input labels and their inverses occur in the final words. -/
open Set TopologicalSpace
namespace Paper9.Cut

variable {G X : Type} [Group G] [MulAction G X]
    {n : ℕ} {S : Set G} {g : G} {C : Set X → Prop} {A B : Set X}

theorem Words.list (h : Words S n g) :
    ∃ w : List G, w.length ≤ n ∧ (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.prod = g := by
  induction h with
  | one k => exact ⟨[],by simp⟩
  | @letter g hg => exact ⟨[g],by simp [hg]⟩
  | inv _ ih =>
    obtain ⟨w,b,d,rfl⟩ := ih
    refine ⟨(w.map fun x => x⁻¹).reverse,by simpa using b,?_,w.prod_inv_reverse.symm⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    simpa only [inv_inv] using (d x hx).symm
  | mul _ _ l r =>
    obtain ⟨u,b,d,rfl⟩ := l
    obtain ⟨v,c,e,rfl⟩ := r
    refine ⟨u ++ v,by simpa using Nat.add_le_add b c,?_,List.prod_append⟩
    exact fun x hx => (List.mem_append.mp hx).elim (d x) (e x)
  | mono _ le ih =>
    obtain ⟨w,b,d,e⟩ := ih
    exact ⟨w,b.trans le,d,e⟩

/-- §3.1. For any parameters allowed by (2), every output word
has length at most (2r+1)(8n+1), where r counts the rounds. -/
theorem word_bound_with [Countable G] (h : Amenable G) (law : Law G C) (a : C A) (b : C B)
    (k r : ℕ) (lo : n * Width n ≤ 2^k) (hi : 3^k ≤ (r+1)*(n+1))
    (p : Chart G C A B (Fin (n+1)) (Fin n))
    (letters : ∀ i x, x ∈ A → (p.step i x).1 ∈ S) :
    ∃ q : Chart G C A B (Fin 1) (Fin 1), ∀ i x,
      ∃ w : List G, w.length ≤ (2*r+1)*(8*n+1) ∧
        (∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) ∧ w.prod = (q.step i x).1 := by
  have bound : ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
      [MulAction G Z] [ContinuousConstSMul G Z], ∀ U V : Set Z, IsClopen U → IsClopen V →
        Short G S 1 U V (n+1) n → Short G S (r*((8*n+1)+(8*n+1)) + 1 + 8*n) U V 1 1 := by
    intro Z _ _ _ _ _ U V u v
    exact short_parameters (fun _ _ => short_reserve)
      (fun _ _ hu hv k _ => short_shrink (h.action Z) hu hv k) k r lo hi u v
  obtain ⟨q,t⟩ := short_transfer_all law a b S n (r*((8*n+1)+(8*n+1)) + 1 + 8*n) p letters bound
  have eq : r*((8*n+1)+(8*n+1)) + 1 + 8*n = (2*r+1)*(8*n+1) := by
    rw [Nat.mul_add r, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]
    omega
  rw [eq] at t
  exact ⟨q,fun i x => (t i x).list⟩

/-- The cost of the uniform choice in Proposition 3, in the printed form. -/
lemma budget_eq (n : ℕ) : budget n = (2*3^(n*(2*n+1))+1)*(8*n+1) := by
  unfold budget
  rw [show Width n = 2*n+1 by unfold Width; omega]
  rw [Nat.mul_add (3^_), Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]
  omega

/-- §3.1. Uniform bound after Theorem A. -/
theorem word_bound [Countable G] (h : Amenable G) (law : Law G C) (a : C A) (b : C B)
    (p : Chart G C A B (Fin (n+1)) (Fin n))
    (letters : ∀ i x, x ∈ A → (p.step i x).1 ∈ S) :
    ∃ q : Chart G C A B (Fin 1) (Fin 1), ∀ i x,
      ∃ w : List G, w.length ≤ budget n ∧
        (∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) ∧ w.prod = (q.step i x).1 := by
  let k := n * Width n
  have lo := (Nat.lt_two_pow_self (n := k)).le
  have hi : 3^k ≤ (3^k+1)*(n+1) := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [budget_eq, ← show Width n = 2*n+1 by unfold Width; omega]
  exact word_bound_with h law a b k (3^k) lo hi p letters

section Sheets

variable {I : Type} [Finite I] {D : Set (X × I) → Prop} {U V : Set (X × I)}

/-- §3.1. Forgetting the sheet permutation sends a word to a word
of the same length. Only original group motions and inverses occur. -/
theorem stack_word_bound [Countable G] (h : Amenable G)
    (law : Law (G × Equiv.Perm I) D) (u : D U) (v : D V)
    (k r : ℕ) (lo : n * Width n ≤ 2^k) (hi : 3^k ≤ (r+1)*(n+1))
    (p : Chart (G × Equiv.Perm I) D U V (Fin (n+1)) (Fin n))
    (letters : ∀ i x, x ∈ U → (p.step i x).1.1 ∈ S) :
    ∃ q : Chart (G × Equiv.Perm I) D U V (Fin 1) (Fin 1), ∀ i x,
      ∃ w : List G, w.length ≤ (2*r+1)*(8*n+1) ∧
        (∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) ∧ w.prod = (q.step i x).1.1 := by
  obtain ⟨q,hq⟩ := word_bound_with (S := Prod.fst ⁻¹' S)
    (on_sheets h I) law u v k r lo hi p letters
  refine ⟨q,fun i x => ?_⟩
  obtain ⟨w,l,mem,e⟩ := hq i x
  refine ⟨w.map Prod.fst, by simpa using l, ?_, ?_⟩
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    exact mem g hg
  · rw [← e]
    exact (map_list_prod (MonoidHom.fst G (Equiv.Perm I)) w).symm

/-- The example at the end of §3.1. Five selections and sixty rounds
give at most 121 · 25 = 3025 original letters per output motion. -/
theorem four_three_word_bound [Countable G] (h : Amenable G)
    (law : Law (G × Equiv.Perm I) D) (u : D U) (v : D V)
    (p : Chart (G × Equiv.Perm I) D U V (Fin 4) (Fin 3))
    (letters : ∀ i x, x ∈ U → (p.step i x).1.1 ∈ S) :
    ∃ q : Chart (G × Equiv.Perm I) D U V (Fin 1) (Fin 1), ∀ i x,
      ∃ w : List G, w.length ≤ 3025 ∧
        (∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) ∧ w.prod = (q.step i x).1.1 :=
  stack_word_bound (n := 3) h law u v 5 60 (by decide) (by decide) p letters

end Sheets
end Paper9.Cut
