import AmenableToasts.Moves

/-! # From recurrent families of cells to a toast

This is the construction in the proof of Lemma 5 of the paper. For every stage `k` let a Borel
family `Φ k` of finite cells be given. A cell is a class of a symmetric and transitive relation, and
the points outside all cells are not related to themselves.
The construction keeps an equivalence relation `run k`. At stage `k` a cell of `Φ k` is enlarged
twice, and all classes of `run k` that it meets are added. The first enlargement is a cell of the
toast. The second one is merged into `run (k+1)`, and it gives the margin. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves)
open Relation (Comp)

variable {G X : Type*} [Group G] [MulAction G X]

/-! ### One stage -/

/-- One enlargement, the relation `Z_k` of the paper: a class of `Q`, a step by an element of `v`,
and a class of `Q`. -/
def zone (v : Finset G) (Q : X → X → Prop) : X → X → Prop := Comp Q (Comp (Adj v) Q)

/-- The cells of `Φ`, enlarged by `Z`. -/
def grow (Z Φ : X → X → Prop) : X → X → Prop := Comp Z (Comp Φ Z)

/-- The data of one stage. The last condition says that different cells of `Φ` stay apart after
two enlargements of each. -/
structure Stage (v : Finset G) (Q Φ : X → X → Prop) : Prop where
  moves : SymmMoves v
  equiv : Equivalence Q
  rev : ∀ x y, Φ x y → Φ y x
  join : ∀ x y z, Φ x y → Φ y z → Φ x z
  apart : ∀ x a b c y, zone v Q x a → zone v Q a b → zone v Q b c → zone v Q c y →
    Φ x x → Φ y y → Φ x y

namespace Stage
variable {v : Finset G} {Q Φ : X → X → Prop} (s : Stage v Q Φ) {x y z : X}
include s

theorem zone_adj (h : Adj v x y) : zone v Q x y := ⟨x,s.equiv.refl x,y,h,s.equiv.refl y⟩

theorem zone_self (x : X) : zone v Q x x := s.zone_adj (adj_self s.moves.1 x)

theorem zone_rev (h : zone v Q x y) : zone v Q y x := by
  obtain ⟨a,p,b,q,r⟩ := h
  exact ⟨b,s.equiv.symm r,a,adj_symm s.moves q,s.equiv.symm p⟩

theorem zone_right (h : zone v Q x y) (k : Q y z) : zone v Q x z := by
  obtain ⟨a,p,b,q,r⟩ := h
  exact ⟨a,p,b,q,s.equiv.trans r k⟩

theorem left (h : Φ x y) : Φ x x := s.join _ _ _ h (s.rev _ _ h)

theorem right (h : Φ x y) : Φ y y := s.join _ _ _ (s.rev _ _ h) h

/-! The first enlargement. -/

theorem one_rev (h : grow (zone v Q) Φ x y) : grow (zone v Q) Φ y x := by
  obtain ⟨a,p,b,q,r⟩ := h
  exact ⟨b,s.zone_rev r,a,s.rev _ _ q,s.zone_rev p⟩

/-- Cells of the first enlargement that are joined by a step coincide. -/
theorem one_near {x' y' : X} (h : grow (zone v Q) Φ x x') (k : grow (zone v Q) Φ y y')
    (e : Adj v x y) : grow (zone v Q) Φ x y' := by
  obtain ⟨a,p,b,q,-⟩ := h
  obtain ⟨c,p',d,q',r'⟩ := k
  exact ⟨a,p,d,s.join _ _ _ (s.apart a x y c c (s.zone_rev p) (s.zone_adj e) p' (s.zone_self c)
    (s.left q) (s.left q')) q',r'⟩

theorem one_join (h : grow (zone v Q) Φ x y) (k : grow (zone v Q) Φ y z) :
    grow (zone v Q) Φ x z := by
  obtain ⟨a,p,b,q,r⟩ := h
  obtain ⟨c,p',d,q',r'⟩ := k
  exact ⟨a,p,d,s.join _ _ _ q (s.join _ _ _ (s.apart b y c c c r p' (s.zone_self c)
    (s.zone_self c) (s.right q) (s.left q')) q'),r'⟩

theorem one_right (h : grow (zone v Q) Φ x y) (k : Q y z) : grow (zone v Q) Φ x z := by
  obtain ⟨a,p,b,q,r⟩ := h
  exact ⟨a,p,b,q,s.zone_right r k⟩

/-- All points that one step leads to from a point of a cell of `Φ` lie in one cell. -/
theorem one_of (h : Φ x x) (p : Adj v x y) (q : Adj v x z) : grow (zone v Q) Φ y z :=
  ⟨x,s.zone_adj (adj_symm s.moves p),x,h,s.zone_adj q⟩

/-! The second enlargement. -/

theorem two_rev (h : grow (Comp (zone v Q) (zone v Q)) Φ x y) :
    grow (Comp (zone v Q) (zone v Q)) Φ y x := by
  obtain ⟨a,⟨t,p,p'⟩,b,q,u,r,r'⟩ := h
  exact ⟨b,⟨u,s.zone_rev r',s.zone_rev r⟩,a,s.rev _ _ q,t,s.zone_rev p',s.zone_rev p⟩

theorem two_join (h : grow (Comp (zone v Q) (zone v Q)) Φ x y)
    (k : grow (Comp (zone v Q) (zone v Q)) Φ y z) : grow (Comp (zone v Q) (zone v Q)) Φ x z := by
  obtain ⟨a,p,b,q,u,r,r'⟩ := h
  obtain ⟨c,⟨t,o,o'⟩,d,q',w⟩ := k
  exact ⟨a,p,d,s.join _ _ _ q (s.join _ _ _ (s.apart b u y t c r r' o o' (s.right q)
    (s.left q')) q'),w⟩

theorem two_right (h : grow (Comp (zone v Q) (zone v Q)) Φ x y) (k : Q y z) :
    grow (Comp (zone v Q) (zone v Q)) Φ x z := by
  obtain ⟨a,p,b,q,u,r,r'⟩ := h
  exact ⟨a,p,b,q,u,r,s.zone_right r' k⟩

/-- **The margin.** One step from a cell of the first enlargement leads to the second one. -/
theorem margin {a a' b c : X} (h : grow (zone v Q) Φ a a') (p : Adj v a b) (q : Adj v a' c) :
    grow (Comp (zone v Q) (zone v Q)) Φ b c := by
  obtain ⟨t,k,u,l,r⟩ := h
  exact ⟨t,⟨a,s.zone_rev (s.zone_adj p),k⟩,u,l,a',r,s.zone_adj q⟩

/-- Merge the cells of the second enlargement. -/
theorem next_equiv : Equivalence fun x y => grow (Comp (zone v Q) (zone v Q)) Φ x y ∨ Q x y where
  refl x := Or.inr (s.equiv.refl x)
  symm h := h.imp s.two_rev s.equiv.symm
  trans := by
    rintro x y z (h|h) (k|k)
    · exact Or.inl (s.two_join h k)
    · exact Or.inl (s.two_right h k)
    · exact Or.inl (s.two_rev (s.two_right (s.two_rev k) (s.equiv.symm h)))
    · exact Or.inr (s.equiv.trans h k)

end Stage

/-! ### All stages -/

/-- The families of cells for all stages. The set `E k` bounds the cells of stage `k`. Points of
different cells are not joined by elements of `A k`, and `A (k+1)` is large compared with `A k` and
`E k`. -/
structure Families [MeasurableSpace X] (A E : ℕ → Finset G) (Φ : ℕ → X → X → Prop) : Prop where
  symm : ∀ k, SymmMoves (A k)
  one : ∀ k, 1 ∈ E k
  growth : ∀ k, (A k*E k*A k*A k*(A k*E k*A k))^4 ⊆ A (k+1)
  bounded : ∀ k, Bounded (E k) (Φ k)
  rev : ∀ k x y, Φ k x y → Φ k y x
  join : ∀ k x y z, Φ k x y → Φ k y z → Φ k x z
  apart : ∀ k x y, Adj (A k) x y → Φ k x x → Φ k y y → Φ k x y

/-- The steps of stage `k`, the set `V_k` of the paper. -/
def steps (A : ℕ → Finset G) : ℕ → Finset G
  | 0 => {1}
  | k+1 => A k

/-- A bound for the equivalence relation of stage `k`, the set `q_k` of the paper. -/
def size (A E : ℕ → Finset G) : ℕ → Finset G
  | 0 => {1}
  | k+1 => A k*E k*A k

/-- The equivalence relation `Q_k` of stage `k`. It is `K_k⁺ ∪ Q_k` at the next stage. -/
def run (A : ℕ → Finset G) (Φ : ℕ → X → X → Prop) : ℕ → X → X → Prop
  | 0 => Eq
  | k+1 => fun x y => grow (Comp (zone (steps A k) (run A Φ k)) (zone (steps A k) (run A Φ k)))
      (Φ k) x y ∨ run A Φ k x y

/-- The cells of the toast, the family `K_k` of the paper. -/
def cell (A : ℕ → Finset G) (Φ : ℕ → X → X → Prop) (k : ℕ) : X → X → Prop :=
  grow (zone (steps A k) (run A Φ k)) (Φ k)

namespace Families
variable [MeasurableSpace X] {A E : ℕ → Finset G} {Φ : ℕ → X → X → Prop} (f : Families A E Φ)
include f

theorem one_steps (k : ℕ) : SymmMoves (steps A k) := by
  cases k with
  | zero => exact ⟨Finset.mem_singleton_self 1,fun g h => by
      rw [Finset.mem_singleton.mp h,inv_one]; exact Finset.mem_singleton_self 1⟩
  | succ k => exact f.symm k

theorem one_size (k : ℕ) : 1 ∈ size A E k := by
  cases k with
  | zero => exact Finset.mem_singleton_self 1
  | succ k => exact one_mem_mul (one_mem_mul (f.symm k).1 (f.one k)) (f.symm k).1

/-- Four enlargements stay below `A k`. This is (2) in the paper. -/
theorem width (k : ℕ) : (size A E k*steps A k*size A E k)^4 ⊆ A k := by
  cases k with
  | zero =>
    rw [size,steps,Finset.singleton_mul_singleton,Finset.singleton_mul_singleton,mul_one,mul_one,
      Finset.singleton_pow,one_pow]
    exact Finset.singleton_subset_iff.mpr (f.symm 0).1
  | succ k => exact f.growth k

theorem one_zone (k : ℕ) : 1 ∈ size A E k*steps A k*size A E k :=
  one_mem_mul (one_mem_mul (f.one_size k) (f.one_steps k).1) (f.one_size k)

theorem width_le (k : ℕ) {n : ℕ} (hn : n ≤ 4) :
    (size A E k*steps A k*size A E k)^n ⊆ A k :=
  (Finset.pow_subset_pow_right (f.one_zone k) hn).trans (f.width k)

theorem size_le (k : ℕ) : size A E k ⊆ A k := by
  refine (sub_mul_left (one_mem_mul (f.one_size k) (f.one_steps k).1)).trans ?_
  simpa only [pow_one] using f.width_le k (n := 1) (by omega)

theorem steps_le (k : ℕ) : steps A k ⊆ A k := by
  refine ((sub_mul_left (f.one_size k)).trans (sub_mul_right (f.one_size k))).trans ?_
  simpa only [pow_one] using f.width_le k (n := 1) (by omega)

theorem inner_le (k : ℕ) : A k ⊆ size A E (k+1) := by
  rw [size]
  exact sub_mul_left (one_mem_mul (f.symm k).1 (f.one k))

variable [Countable G] [StandardBorelSpace X] (hm : ∀ g : G, Measurable fun x : X => g • x)
include hm

omit f in
theorem bounded_zone {k : ℕ} (h : Bounded (size A E k) (run A Φ k)) :
    Bounded (size A E k*steps A k*size A E k) (zone (steps A k) (run A Φ k)) :=
  h.comp hm ((Bounded.adj hm _).comp hm h)

theorem stage_of {k : ℕ} (e : Equivalence (run A Φ k)) (h : Bounded (size A E k) (run A Φ k)) :
    Stage (steps A k) (run A Φ k) (Φ k) where
  moves := f.one_steps k
  equiv := e
  rev := f.rev k
  join := f.join k
  apart x a b c y p q r t hx hy := by
    have z := (bounded_zone hm h).near
    refine f.apart k x y (adj_mono (f.width k) ?_) hx hy
    have := adj_trans (z _ _ p) (adj_trans (z _ _ q) (adj_trans (z _ _ r) (z _ _ t)))
    rwa [show (size A E k*steps A k*size A E k)^4 = (size A E k*steps A k*size A E k)*
      (size A E k*steps A k*size A E k)*(size A E k*steps A k*size A E k)*
      (size A E k*steps A k*size A E k) by simp only [pow_succ,pow_zero,one_mul]]

theorem good (k : ℕ) : Equivalence (run A Φ k) ∧ Bounded (size A E k) (run A Φ k) := by
  induction k with
  | zero => exact ⟨eq_equivalence,Bounded.eq⟩
  | succ k ih =>
    have z := bounded_zone hm ih.2
    have zz : Bounded (A k)
        (Comp (zone (steps A k) (run A Φ k)) (zone (steps A k) (run A Φ k))) := by
      refine (z.comp hm z).mono ?_
      rw [← pow_two]
      exact f.width_le k (by omega)
    refine ⟨(f.stage_of hm ih.1 ih.2).next_equiv,Bounded.or ?_ ?_⟩
    · exact zz.comp hm ((f.bounded k).comp hm zz)
    · exact ih.2.mono ((f.size_le k).trans (f.inner_le k))

theorem stage (k : ℕ) : Stage (steps A k) (run A Φ k) (Φ k) :=
  f.stage_of hm (f.good hm k).1 (f.good hm k).2

/-- The cells of the toast have bounded size at each stage. -/
theorem cell_bounded (k : ℕ) : Bounded (A k*E k*A k) (cell A Φ k) := by
  have z := (bounded_zone hm (f.good hm k).2).mono (E := A k)
    (by simpa only [pow_one] using f.width_le k (n := 1) (by omega))
  exact z.comp hm ((f.bounded k).comp hm z)

omit f hm [Countable G] [StandardBorelSpace X] [MeasurableSpace X] in
theorem run_mono {m n : ℕ} (h : m ≤ n) {x y : X} (k : run A Φ m x y) : run A Φ n x y := by
  induction n,h using Nat.le_induction with
  | base => exact k
  | succ n _ ih => exact Or.inr ih

/-- Cells of one stage are apart. -/
theorem cell_apart {k : ℕ} {x y : X} (hx : cell A Φ k x x) (hy : cell A Φ k y y)
    (e : Adj (steps A k) x y) : cell A Φ k x y :=
  (f.stage hm k).one_near hx hy e

/-- A cell of an earlier stage that comes near a cell of a later stage lies inside it, with a
margin. -/
theorem cell_nest {m n : ℕ} (h : m < n) {a a' b c : X} (p : cell A Φ m a a') (q : cell A Φ n b b)
    (r : Adj (steps A m) a b) (t : Adj (steps A m) a' c) : cell A Φ n b c :=
  (f.stage hm n).one_right q (run_mono h (Or.inl ((f.stage hm m).margin p r t)))

end Families
end AmenableToasts
