import Paper5.ShapePlacement
import Paper5.ReductionRoutes

/-! # From separated outer marks to admissible holes for routing -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G) (P : Set (Mark G)) (n : ℕ)

def region := {x | ∃ p ∈ P, x ∈ hole J p.1 p.2}

def largest := max 1 ((range n).sup fun i => (J i).B.card)

structure Scattered : Prop where
  bounds : ∀ p ∈ P, p.2 < n
  far : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Apart D J p q

variable {D J P n} {F : ℕ → Space S k H} {C l η : ℝ}

theorem Placed.scattered {m} (h : Placed D J P n m) : Scattered D J P n :=
  ⟨fun p hp => (h.bounds p hp).2,h.far⟩

theorem adjacent_same (hr : Ready D J C l n) (h : Scattered D J P n)
    {p q : Mark G} (hp : p ∈ P) (hq : q ∈ P)
    {x y : G} (hx : x ∈ hole J p.1 p.2) (hy : y ∈ hole J q.1 q.2)
    (near : D.d x y ≤ 1) : p = q := by
  by_contra ne
  have := hr.b_gap (min p.2 q.2) ((min_le_left _ _).trans_lt (h.bounds p hp))
  have := h.far p hp q hq ne x hx y hy
  omega

theorem region_eq (hr : Ready D J C l n) (h : Scattered D J P n) :
    region J P = occupied J (descendants J P) n := by
  ext x
  constructor
  · rintro ⟨p,hp,hx⟩
    exact ⟨p.2,h.bounds _ hp,p.1,member_desc hp,hx⟩
  · rintro ⟨i,_,g,⟨p,hp,he⟩,hx⟩
    exact ⟨p,hp,(branch_sub hr (h.bounds _ hp) he).2 hx⟩

theorem region_good (hr : Ready D J C l n) (hh : History D J F n)
    (h : Placed D J P n 0) (hC : 0 ≤ C) (hp : 0 < l) (hl : l < C * η)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U) :
    Good S C (l - loss J n) (region J P) := by
  rw [region_eq hr h.scattered]
  exact good_occupied hr (h.marked hr hh) hC hp hl hexp

/-- Outer holes are the pieces in the bounded-hole bypass lemma. -/
def routingHoles (hr : Ready D J C l n) (h : Scattered D J P n) :
    Holes S (region J P) (largest J n) := by
  let pick (x : G) := if hx : x ∈ region J P then
    hole J hx.choose.1 hx.choose.2 else ∅
  refine ⟨pick,fun x hx => ?_,fun x hx => ?_,?_⟩
  · unfold pick
    rw [dite_eq_left hx]
    exact hx.choose_spec.2
  · unfold pick
    rw [dite_eq_left hx,hole_card]
    exact (le_sup (f := fun i => (J i).B.card) (mem_range.mpr
      (h.bounds _ hx.choose_spec.1))).trans (le_max_right _ _)
  · rintro x hx y hy ⟨s,hs,rfl⟩
    unfold pick
    rw [dite_eq_left hx,dite_eq_left hy,adjacent_same hr h hx.choose_spec.1 hy.choose_spec.1
      hx.choose_spec.2 hy.choose_spec.2 (D.step _ _ hs)]

end Paper5.Reduction.Shapes
