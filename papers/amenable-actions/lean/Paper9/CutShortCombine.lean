import Paper9.CutLength
import Paper9.CutShortFew
import Paper9.CutTile

/-! §3.1. Quantitative form of Proposition 3. Stacking and
discarding rows preserve length bounds. Composition adds them.
The final choice between disjoint targets costs no letters. -/

open Set Filter
open scoped Classical
namespace Paper9.Cut

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    {S : Set G} {A B C : Set X} {m n k l L K : ℕ}

namespace Short

lemma mono (h : Short G S L A B m n) (le : L ≤ K) : Short G S K A B m n := by
  obtain ⟨p,b⟩ := h
  exact ⟨p,fun i x => (b i x).mono le⟩

lemma weaken (h : Short G S L A B m n) (hl : k ≤ m) (hr : n ≤ l) :
    Short G S L A B k l := by
  obtain ⟨p,b⟩ := h
  exact ⟨p.relabel (Fin.castLEEmb hl) (Fin.castLEEmb hr),fun i x => b (Fin.castLEEmb hl i) x⟩

lemma scale (h : Short G S L A B m n) (k : ℕ) : Short G S L A B (k*m) (k*n) := by
  obtain ⟨p,b⟩ := h
  exact ⟨(p.stack (Fin k)).relabel finProdFinEquiv.symm.toEmbedding finProdFinEquiv.toEmbedding,
    fun i x => b (finProdFinEquiv.symm i).2 x⟩

lemma trans [ContinuousConstSMul G X] (h : Short G S L A B m n) (j : Short G S K B C n k) :
    Short G S (L+K) A C m k := by
  obtain ⟨p,b⟩ := h
  obtain ⟨q,c⟩ := j
  rw [Nat.add_comm]
  exact ⟨p.trans q,fun i x => (c (p.step i x).2 ((p.step i x).1 • x)).mul (b i x)⟩

lemma combine {U R : Set X} (hu : IsClopen U) (hr : R ⊆ B)
    (h : Short G S L (A \ U) (B \ R) m n) (t : Short G S L U R m n) :
    Short G S L A B m n := by
  obtain ⟨p,bp⟩ := h
  obtain ⟨q,bq⟩ := t
  let z (i) (x : X) := if x ∈ U then q.step i x else p.step i x
  refine ⟨⟨z,?_,?_,?_⟩,?_⟩
  · intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(test hu).eventually_eq x,(p.lc i).eventually_eq x,
      (q.lc i).eventually_eq x] with y h a b
    simp only [z,h,a,b]
  · intro i x hx
    by_cases a : x ∈ U
    · simpa [z,a] using hr (q.into i x a)
    simpa [z,a] using (p.into i x ⟨hx,a⟩).1
  · intro i j x y hx hy e f
    by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> simp only [z,a,b,ite_true,ite_false] at e f
    · exact q.inj i j x y a b e f
    · exact ((p.into j y ⟨hy,b⟩).2 (f ▸ q.into i x a)).elim
    · exact ((p.into i x ⟨hx,a⟩).2 (f.symm ▸ q.into j y b)).elim
    exact p.inj i j x y ⟨hx,a⟩ ⟨hy,b⟩ e f
  · intro i x
    change Words S L (z i x).1
    by_cases a : x ∈ U
    · simpa only [z,ite_eq_left a] using bq i x
    simpa only [z,ite_eq_right a] using bp i x

end Short

/-- Up to q alternating pairs, one original move and the final
move into the reserve, with q chosen as in Proposition 3. -/
def budget (n : ℕ) : ℕ :=
  3^(n * Width n) * ((8*n+1)+(8*n+1)) + 1 + 8*n

/-- §3.1. Allow every pair of parameters satisfying (2). The unmatched
part takes at most q alternating pairs, then the two reserve moves. -/
theorem short_parameters [ContinuousConstSMul G X] [CompactSpace X]
    (reserve : ∀ A B : Set X, IsClopen A → IsClopen B → Short G S 1 A B (n+1) n →
      ∃ R ⊆ B, IsClopen R ∧ Short G S (8*n+1) A (B \ R) (n+1) (n+1) ∧
        Short G S (8*n) B R 1 (Width n))
    (shrink : ∀ A B : Set X, IsClopen A → IsClopen B → ∀ k L,
      Short G S L A B (3^k) (2^k) → Short G S L A B 1 1)
    (k q : ℕ) (lo : n * Width n ≤ 2^k) (hi : 3^k ≤ (q+1)*(n+1))
    (ha : IsClopen A) (hb : IsClopen B) (h : Short G S 1 A B (n+1) n) :
    Short G S (q*((8*n+1)+(8*n+1)) + 1 + 8*n) A B 1 1 := by
  obtain ⟨R,hr,c,j,p⟩ := reserve A B ha hb h
  obtain ⟨U,_,d,w,t⟩ := short_few ha (hb.inter c.compl) j q
  have last := p.scale n
  rw [Nat.mul_one] at last
  have u := ((t.trans h).trans last).weaken hi lo
  exact Short.combine d hr (w.mono (by omega)) (shrink U R d c k _ u)

/-- §3.1. The uniform choice in Proposition 3. -/
theorem short_comparison [ContinuousConstSMul G X] [CompactSpace X]
    (reserve : ∀ A B : Set X, IsClopen A → IsClopen B → Short G S 1 A B (n+1) n →
      ∃ R ⊆ B, IsClopen R ∧ Short G S (8*n+1) A (B \ R) (n+1) (n+1) ∧
        Short G S (8*n) B R 1 (Width n))
    (shrink : ∀ A B : Set X, IsClopen A → IsClopen B → ∀ k L,
      Short G S L A B (3^k) (2^k) → Short G S L A B 1 1)
    (ha : IsClopen A) (hb : IsClopen B) (h : Short G S 1 A B (n+1) n) :
    Short G S (budget n) A B 1 1 := by
  let k := n * Width n
  have lo := (Nat.lt_two_pow_self (n := k)).le
  have hi : 3^k ≤ (3^k+1)*(n+1) := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact short_parameters reserve shrink k (3^k) lo hi ha hb h

end Paper9.Cut
