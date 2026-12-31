import RandomFinitePartitions.Shape

/-! # §3. Finite row problems, retaining the ambient support balls -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

def dist {Z : Type} (u v : Z → ℝ) := ∑' z, |u z - v z|

def Row (B : Geometry E) (S : ℕ) (x : X) (u : X → ℝ) :=
  (∀ z, 0 ≤ u z) ∧ (∀ z, z ∉ B.W S x → u z = 0) ∧ (∑' z, u z) = 1

def Rows (B : Geometry E) (r S : ℕ) (Y : Set X) (t : ℝ) :=
  0 ≤ t ∧ ∃ p : X → X → ℝ, (∀ x ∈ Y, Row B S x (p x)) ∧
    ∀ x ∈ Y, ∀ y ∈ Y, y ∈ B.W r x → dist (p x) (p y) ≤ t

def Matrix (c : Code) (t : ℝ) (p : ℕ → ℕ → ℝ) :=
  (∀ i, (i,i) ∈ c.1 → (∀ j, 0 ≤ p i j) ∧ (∀ j, (i,j) ∉ c.2 → p i j = 0) ∧
    (∑' j, p i j) = 1) ∧
  ∀ i k, (i,k) ∈ c.1 → dist (p i) (p k) ≤ t

variable (D : Listing E) (J : Random E Ω) (B : Geometry E) (r S : ℕ)

theorem tally (a : X) (u : X → ℝ) (h : ∀ z, ¬ E.r a z → u z = 0) :
    (∑' z, u z) = ∑' i, if first D a i then u (D.atIndex a i) else 0 := by
  rw [first_occurrence D a u h]
  apply tsum_congr
  intro i
  split <;> split <;> first | rfl | contradiction

theorem solve (s : Ω × X) {t : ℝ} (h : Rows B r S {x | (J.part s.1).r s.2 x} t) :
    ∃ p, Matrix (code D J B r S s) t p := by
  obtain ⟨_,u,row,pair⟩ := h
  let z := D.atIndex s.2
  let p (i j : ℕ) := if first D s.2 j then u (z i) (z j) else 0
  have sub (i) (hi : (J.part s.1).r s.2 (z i)) (x) (e : ¬ E.r s.2 x) : u (z i) x = 0 :=
    (row _ hi).2.1 x fun w => e (E.trans (D.related s.2 i) (B.sub _ _ _ w))
  refine ⟨p,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,m,_,_⟩ := (mem_shape D J B r true s i i).mp hi
    have l := row _ m
    refine ⟨fun j => ?_,fun j no => ?_,?_⟩
    · exact ite_nonneg (l.1 _) le_rfl
    · unfold p
      split
      · rename_i hj
        exact l.2.1 _ fun w => no ((mem_shape D J B S false s i j).mpr
          ⟨a,hj,m,w,fun h => by contradiction⟩)
      exact rfl
    exact (tally D s.2 (u (z i)) (sub i m)).symm.trans l.2.2
  · intro i k hik
    obtain ⟨_,_,a,w,b⟩ := (mem_shape D J B r true s i k).mp hik
    have m := b rfl
    refine le_trans ?_ (pair _ a _ m w)
    have off (x) (e : ¬ E.r s.2 x) : |u (z i) x - u (z k) x| = 0 := by
      rw [sub i a x e,sub k m x e,sub_self,abs_zero]
    unfold dist
    rw [tally D s.2 _ off]
    exact le_of_eq (tsum_congr fun j => by
      by_cases hj : first D s.2 j <;> simp [p,z,hj])

def readRow (a : X) (w : ℕ → ℝ) (z : X) := if E.r a z then w (idx D a z) else 0

variable {B r S}

theorem same (s : Ω × X) {x y : X} (a : (J.part s.1).r s.2 x)
    (b : (J.part s.1).r s.2 y) (w : y ∈ B.W r x) :
    (idx D s.2 x,idx D s.2 y) ∈ shape D J B r true s := by
  have u := J.sub _ _ _ a
  have v := J.sub _ _ _ b
  refine (mem_shape _ _ _ _ _ _ _ _).mpr ⟨first_idx D u,first_idx D v,?_,?_,?_⟩
  · rwa [at_idx D u]
  · rwa [at_idx D u,at_idx D v]
  · rw [at_idx D v]
    exact fun _ => b

theorem eval (s : Ω × X) {t : ℝ} {p : ℕ → ℕ → ℝ} (h : Matrix (code D J B r S s) t p)
    {x : X} (a : (J.part s.1).r s.2 x) :
    Row B S x (readRow D s.2 (p (idx D s.2 x))) ∧
      ∀ j, (if first D s.2 j then readRow D s.2 (p (idx D s.2 x)) (D.atIndex s.2 j) else 0)
        = p (idx D s.2 x) j := by
  let i := idx D s.2 x
  obtain ⟨pos,ok,total⟩ := h.1 _ (same D J s a a (B.self r x))
  have e (j : ℕ) : (if first D s.2 j then readRow D s.2 (p i) (D.atIndex s.2 j) else 0)
      = p i j := by
    split
    · rename_i hj
      rw [readRow,ite_eq_left (D.related s.2 j),idx_at D hj]
    · rename_i hj
      exact (ok _ fun w => hj ((mem_shape _ _ _ _ _ _ _ _).mp w).2.1).symm
  refine ⟨⟨fun z => ite_nonneg (pos _) le_rfl,?_,?_⟩,e⟩
  · intro z no
    unfold readRow
    split
    · rename_i hz
      apply ok
      intro m
      have close := ((mem_shape D J B S false s i (idx D s.2 z)).mp m).2.2.2.1
      unfold i at close
      rw [at_idx D hz,at_idx D (J.sub _ _ _ a)] at close
      exact no close
    exact rfl
  · rw [tally D s.2 (readRow D s.2 (p (idx D s.2 x))) (fun z n => ite_eq_right n)]
    exact (tsum_congr e).trans total

theorem eval_pair (s : Ω × X) {t : ℝ} {p : ℕ → ℕ → ℝ} (h : Matrix (code D J B r S s) t p)
    {x y : X} (a : (J.part s.1).r s.2 x) (b : (J.part s.1).r s.2 y) (w : y ∈ B.W r x) :
    dist (readRow D s.2 (p (idx D s.2 x))) (readRow D s.2 (p (idx D s.2 y))) ≤ t := by
  refine le_trans ?_ (h.2 _ _ (same D J s a b w))
  unfold dist
  rw [tally D s.2 _ (fun z n => by simp [readRow,n])]
  apply le_of_eq
  apply tsum_congr
  intro j
  rw [← (eval D J s h a).2 j,← (eval D J s h b).2 j]
  by_cases l : first D s.2 j
  · rw [ite_eq_left l,ite_eq_left l,ite_eq_left l]
  rw [ite_eq_right l,ite_eq_right l,ite_eq_right l,sub_self,abs_zero]

/-- One table per countable shape, transported from the same anchor at
every member of a class. Columns may fall outside that class. -/
theorem assign [StandardBorelSpace X] {t : ℝ}
    (h : ∀ Y : Set X, Y.Finite → Y.Nonempty → Rows B r S Y t) :
    ∃ p : Ω → X → X → ℝ, Measurable (fun z : Ω × X × X => p z.1 z.2.1 z.2.2) ∧
      (∀ ω x, Row B S x (p ω x)) ∧ ∀ ω x y, (J.part ω).r x y → y ∈ B.W r x →
        dist (p ω x) (p ω y) ≤ t := by
  let D := B.listed.some
  have tables (c : Code) : ∃ p, (∃ u, Matrix c t u) → Matrix c t p := by
    by_cases e : ∃ u, Matrix c t u
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose A work using tables
  let c := code D J B r S
  have valid (ω : Ω) (x : X) : Matrix (c (ω,x)) t (A (c (ω,x))) :=
    work _ (solve D J B r S _ (h _ ((J.part ω).fin x) ⟨x,(J.part ω).refl x⟩))
  obtain ⟨a,ma,hit,eq⟩ := representative D J
  let p (ω : Ω) (x : X) :=
    readRow D (a (ω,x)) (A (c (ω,a (ω,x))) (idx D (a (ω,x)) x))
  refine ⟨p,?_,fun ω x => (eval D J _ (valid ω _) ((J.part ω).symm (hit ω x))).1,?_⟩
  · let v (z : Ω × X × X) := a (z.1,z.2.1)
    have mv : Measurable v := ma.comp (measurable_fst.prodMk measurable_snd.fst)
    have mc : Measurable fun z : Ω × X × X => c (z.1,v z) :=
      (measurable_code D J B r S).comp (measurable_fst.prodMk mv)
    exact Measurable.ite ((measurable_rel D).comp (mv.prodMk measurable_snd.snd)).setOf
      ((measurable_of_countable fun z : Code × ℕ × ℕ => A z.1 z.2.1 z.2.2).comp
        (mc.prodMk (((measurable_idx D).comp (mv.prodMk measurable_snd.fst)).prodMk
          ((measurable_idx D).comp (mv.prodMk measurable_snd.snd))))) measurable_const
  · intro ω x y xy w
    unfold p
    rw [← eq ω x y xy]
    have m := (J.part ω).symm (hit ω x)
    exact eval_pair D J _ (valid ω _) m ((J.part ω).trans m xy) w

end RandomFinitePartitions.Fixed
