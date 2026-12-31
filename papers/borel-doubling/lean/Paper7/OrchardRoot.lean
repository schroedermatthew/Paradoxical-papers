import Paper7.OrchardFlow

/-! # Paper 7 §13.2. Selecting the common realization

The invariant set below is obtained by following all finite words from
one good sample. The selection does not test the measurability of the
desired outcome R. It tests vanishing scores instead.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Classical Function Set MeasureTheory

namespace Paper7.TreeGame.Orchard
open Port

variable {n : ℕ} {p : EdgeField n} {P : Templates n}
    {R : List Bool → Palette n → X n → Prop}

namespace Completion

/-- No divergence and no cost anywhere on one invariant interior.
The type-dependent requirements hold simultaneously on all outlets. -/
theorem full (A : Completion P p R) (hn : 2 ≤ n)
    (hp : ∀ i, Measurable (p i))
    (hb : ∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B)
    (hd : ∀ x, 0 ≤ div p x) :
    ∃ S : Set (Ω n), S.Nonempty ∧ (∀ i x, x ∈ S → P.go i x ∈ S) ∧
      ∀ x ∈ S, div p (A.z x) = 0 ∧
        ∀ i, ¬P.inner x i → R (Port.word x) i (turn i (A.z x)) := by
  obtain ⟨μ,hm,hpμ⟩ := P.stationary hn
  let L : InteriorLaw (Palette n) μ := {
    turn := P.go
    stationary := hpμ
    flow := A.flow
    integrable := A.integrable hp hb
    reverse := A.flip
    hole := fun x => div p (A.z x)
    cost := A.cost
    hole_nonneg := fun x => by exact_mod_cast hd (A.z x)
    cost_nonneg := fun i x => by
      by_cases h : P.inner x i
      · simp [cost,h]
      · exact (A.expense hn x i h).1
    balance := A.balance }
  obtain ⟨x,hx⟩ := L.full
  let S := range fun w : List (Palette n) => w.foldr P.go x
  refine ⟨S,⟨x,[],rfl⟩,?_,?_⟩
  · rintro i y ⟨w,rfl⟩
    exact ⟨i::w,rfl⟩
  · rintro y ⟨w,rfl⟩
    obtain ⟨hole,zero⟩ := hx w
    exact ⟨Int.cast_eq_zero.mp hole,fun i he => (A.expense hn _ i he).2 (zero i)⟩

end Completion

/-- Every nonempty family closed under the internal moves contains a
point of empty type. -/
theorem empty_type (hn : 2 ≤ n) (S : Set (Ω n)) (hne : S.Nonempty)
    (closed : ∀ i x, x ∈ S → P.go i x ∈ S) :
    ∃ x ∈ S, Port.word x = [] := by
  obtain ⟨x,hx⟩ := hne
  suffices ∀ m : ℕ, ∀ y ∈ S, (Port.word y).length = m → ∃ z ∈ S, Port.word z = [] from
    this _ x hx rfl
  intro m
  induction m with
  | zero =>
    exact fun y hy e => ⟨y,hy,List.length_eq_zero_iff.mp e⟩
  | succ m ih =>
    intro y hy e
    have ne : Port.word y ≠ [] := by intro he; simp [he] at e
    have pos : 0 < Port.up n (Port.word y) := by
      rw [Port.up,ite_eq_right ne]
      split <;> omega
    obtain ⟨z,hz,he⟩ := P.link_parent hn y 0 pos
    let i := (P.output 0 (off y)).succ
    have link : P.Adj i y z := .inr hz
    have good : z ∈ S := by rw [← P.via link]; exact closed i y hy
    exact ih z good (by rw [he,List.length_tail,e]; omega)

/-- The empty type and all descendants are kept in the same orbit of
the interval model. Thus every prescribed test holds on the two child
directions, and at all other allowed changes of root. -/
theorem realize (A : Completion P p R) (hn : 2 ≤ n)
    (hp : ∀ i, Measurable (p i))
    (hb : ∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B)
    (hd : ∀ x, 0 ≤ div p x) : Nonempty (Orchard n p R) := by
  obtain ⟨S,hne,stay,ok⟩ := A.full hn hp hb hd
  obtain ⟨r,hr,root⟩ := empty_type hn S hne stay
  let move (i : Palette n) (x : S) : S := ⟨P.go i x.val,stay i _ x.property⟩
  refine ⟨{
    Y := ↥S
    pt := fun x => A.z x.val
    word := fun x => Port.word x.val
    root := ⟨r,hr⟩
    empty := root
    child := fun x b => P.child x.val b
    next := fun x b => move (P.child x.val b) x
    input := ?_
    step := fun x b => (A.project _ _ (P.descend hn x.val b).1).symm
    append := fun x b => (P.descend hn x.val b).2
    covered := fun x => (ok x.val x.property).1
    closed := fun x i h => ⟨move i x,A.project x.val i (P.through hn x.val i h),P.lip _ _⟩
    port := fun x h => (ok _ x.property).2 0 (P.reserved _ h) }⟩
  intro x b
  rw [A.star_eq]
  exact (P.inc _ _ _).mpr ⟨b,0,m_pos hn b,rfl⟩

end Paper7.TreeGame.Orchard
