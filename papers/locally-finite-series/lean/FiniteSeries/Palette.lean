import FiniteSeries.Rank

/-! # §2.1. Finite greedy coloring of the quotient by a finite subgroup -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

variable {W : Finset G}

omit [Group G] in
theorem missing (f : ↥W → ℕ) : ∃ i, i ≤ W.card ∧ ∀ t, f t ≠ i := by
  have h : (Finset.univ.image f).card < (Finset.range (W.card+1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (Finset.card_image_le) (by simp)
  obtain ⟨i,m,n⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨_,Nat.le_of_lt_succ (Finset.mem_range.mp m),fun t v => n
    (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,v⟩)⟩

def spare (f : ↥W → ℕ) := Nat.find (missing f)

def insertAt (W : Finset G) (r f : X → ℕ) (n : ℕ) (x : X) :=
  if r x = n then spare (fun t : ↥W => f (t.val • x)) else f x

def paint (W : Finset G) (r : X → ℕ) : ℕ → X → ℕ
  | 0 => fun _ => 0
  | n+1 => insertAt W r (paint W r n) n

variable {r : X → ℕ} {K : Subgroup G}

omit [MeasurableSpace X] in
theorem paint_inv (cl : Closed K W) (inv : ∀ a ∈ K, ∀ x, r (a • x) = r x)
    (n : ℕ) : ∀ a ∈ K, ∀ x, paint W r n (a • x) = paint W r n x := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    let F := paint W r n
    let s (x : X) := spare (fun t : ↥W => F (t.val • x))
    have lo (a) (ha : a ∈ K) (x) : s (a • x) ≤ s x := by
      apply Nat.find_min'
      have p := Nat.find_spec (missing (W := W) fun t => F (t.val • x))
      refine ⟨p.1,fun t => ?_⟩
      obtain ⟨u,hu,b,hb,e⟩ := cl _ t.property a ha
      change F (t.val • a • x) ≠ _
      rw [← mul_smul,e,mul_smul]
      change paint W r n (b • u • x) ≠ _
      rw [ih _ hb]
      exact p.2 ⟨u,hu⟩
    intro a ha x
    have same : s (a • x) = s x := le_antisymm (lo a ha x)
      (by simpa using lo _ (K.inv_mem ha) (a • x))
    simp only [paint,insertAt,inv _ ha,ih _ ha]
    exact if_congr Iff.rfl same rfl

omit [MeasurableSpace X] in
theorem stable (W : Finset G) (r : X → ℕ) (x) (n : ℕ) (h : r x < n) :
    paint W r n x = paint W r (r x+1) x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : r x = n
    · rw [e]
    rw [paint,insertAt,ite_eq_right e]
    exact ih (by omega)

theorem initial [StandardBorelSpace X] [MeasurableConstSMul G X]
    (K : Subgroup G) (f : (↑K : Set G).Finite) (W : Finset G) (cl : Closed K W)
    (T : Finset G) (sub : T ⊆ W) (sym : ∀ t ∈ T, t⁻¹ ∈ T) :
    ∃ c : X → ℕ, Measurable c ∧ (∀ x, c x ≤ W.card) ∧
      (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧
      ∀ t ∈ T, ∀ x, c (t • x) = c x → ∃ a ∈ K, a • x = t • x := by
  obtain ⟨r,m,i,h⟩ := rank (X := X) K f W cl
  have b (n) : Measurable (paint W r n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      rw [paint]
      exact Measurable.ite (m.eq (measurable_const (a := n))).setOf
        ((measurable_of_countable (spare (W := W))).comp (Measurable.of_eval fun t : ↥W =>
          ih.comp (measurable_const_smul t.val))) ih
  let c x := paint W r (r x+1) x
  have mc : Measurable c := by
    intro S hs
    have eq : c ⁻¹' S = ⋃ n, {x | r x = n} ∩ (paint W r (n+1)) ⁻¹' S := by
      ext x
      simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      constructor
      · exact fun h => ⟨_,rfl,h⟩
      · rintro ⟨_,rfl,h⟩; exact h
    rw [eq]
    exact MeasurableSet.iUnion fun n => (m.eq measurable_const).setOf.inter (b _ hs)
  have p (x) : c x ≤ W.card ∧ ∀ t : ↥W, paint W r (r x) (t.val • x) ≠ c x := by
    unfold c
    rw [paint,insertAt,ite_eq_left rfl]
    exact Nat.find_spec (missing _)
  have diff (x) (t) (ht : t ∈ T) (lt : r (t • x) < r x) : c (t • x) ≠ c x := by
    have v := (p x).2 ⟨t,sub ht⟩
    rw [stable W r _ _ lt] at v
    exact v
  refine ⟨c,mc,fun x => (p x).1,?_,?_⟩
  · intro a ha x
    unfold c
    rw [i _ ha,paint_inv cl i _ _ ha]
  · intro t ht x eq
    apply h t (sub ht) x
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt fun v => diff x t ht v eq)
    intro e
    exact diff (t • x) _ (sym t ht) (by simpa using e) (by simpa using eq.symm)

end Paint
end FiniteSeries
