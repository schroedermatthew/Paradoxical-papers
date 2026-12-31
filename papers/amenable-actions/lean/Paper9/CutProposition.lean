import Paper9.CutFew
import Paper9.CutReserve

/-! §2.4. From the three-to-two test on all finite stacks to every strict ratio. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

def ThreeTwo (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] :=
  ∀ A B : Set X, IsClopen A → IsClopen B → ∀ a b : ℕ,
    Fits G A B (3*a) (2*b) → Fits G A B a b

def Unperforated (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] :=
  ∀ A B : Set X, IsClopen A → IsClopen B → ∀ n : ℕ, 0 < n →
    Fits G A B (n+1) n → Fits G A B 1 1

lemma shrink (ht : ThreeTwo G X) (ha : IsClopen A) (hb : IsClopen B)
    (h : ℕ) (p : Fits G A B (3^h) (2^h)) : Fits G A B 1 1 := by
  induction h with
  | zero => exact p
  | succ h ih =>
    rw [pow_succ',pow_succ'] at p
    exact ih (ht A B ha hb _ _ p)

lemma combine {U R : Set X} (hu : IsClopen U) (hr : R ⊆ B)
    (h : Fits G (A \ U) (B \ R) 1 1) (t : Fits G U R 1 1) : Fits G A B 1 1 := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := t
  let z (i) (x : X) := if x ∈ U then q.step i x else p.step i x
  refine ⟨⟨z,?_,?_,?_⟩⟩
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

variable [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

lemma parameters (ha : IsClopen A) (hb : IsClopen B)
    (j : Fits G A B (n+1) n) (h q : ℕ)
    (lo : n * Width n ≤ 2^h) (hi : 3^h ≤ (q+1)*(n+1)) :
    ∃ R ⊆ B, IsClopen R ∧ ∃ U ⊆ A, IsClopen U ∧
      Fits G (A \ U) (B \ R) 1 1 ∧ Fits G U R (3^h) (2^h) := by
  obtain ⟨R,hr,c,k,p⟩ := lemma1 ha hb j
  obtain ⟨U,hu,d,w,t⟩ := lemma2 ha (hb.inter c.compl) k q
  have last := p.scale n
  rw [Nat.mul_one] at last
  exact ⟨R,hr,c,U,hu,d,w,((t.trans j).trans last).weaken hi lo⟩

theorem proposition3 (ht : ThreeTwo G X) : Unperforated G X := by
  intro A B ha hb n _ j
  let h := n * Width n
  have lo := (Nat.lt_two_pow_self (n := h)).le
  have hi : 3^h ≤ (3^h+1)*(n+1) := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨R,hr,c,U,_,d,w,t⟩ := parameters ha hb j h (3^h) lo hi
  exact combine d hr w (shrink ht d c h t)

end Paper9.Cut
