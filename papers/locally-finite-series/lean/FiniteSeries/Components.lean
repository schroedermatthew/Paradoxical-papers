import FiniteSeries.Cover

/-! # §4.2. Components of a finite Borel partition at scale s -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls
variable (D : Balls G) {m : ℕ} (s : ℕ) (f : X → Fin m)

omit [MeasurableSpace X] in
/-- Walks through a single piece. -/
def Walk : ℕ → X → X → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ g : ↥(D.B s), f x = f (g.val • x) ∧ Walk k (g.val • x) y

def joined (x y : X) := ∃ k, D.Walk s f k x y

omit [MeasurableSpace X] in
theorem joined_equiv : Equivalence (D.joined s f) := by
  have step {x y : X} (e : D.Near s x y) (h : f x = f y) : D.joined s f x y := by
    obtain ⟨g,hg,rfl⟩ := e
    exact ⟨1,⟨g,hg⟩,h,rfl⟩
  have tr {x y z : X} (h : D.joined s f x y) (h' : D.joined s f y z) : D.joined s f x z := by
    obtain ⟨k,hk⟩ := h
    induction k generalizing x with
    | zero =>
      change x = y at hk
      exact hk ▸ h'
    | succ k ih =>
      obtain ⟨g,eq,a⟩ := hk
      obtain ⟨i,hi⟩ := ih a
      exact ⟨i+1,g,eq,hi⟩
  refine ⟨fun _ => ⟨0,rfl⟩,?_,fun h h' => tr h h'⟩
  rintro x y ⟨k,hk⟩
  induction k generalizing x with
  | zero =>
    change x = y at hk
    exact ⟨0,hk.symm⟩
  | succ k ih =>
    obtain ⟨g,eq,a⟩ := hk
    exact tr (ih a) (step (Near.symm ⟨_,g.prop,rfl⟩) eq.symm)

variable [MeasurableConstSMul G X] [MeasurableEq X]

theorem measurable_walk (b : ∀ i, Measurable fun x => f x = i) (k : ℕ) :
    Measurable fun p : X × X => D.Walk s f k p.1 p.2 := by
  induction k with
  | zero => exact measurable_fst.eq measurable_snd
  | succ k ih =>
    simp only [Walk]
    apply Measurable.exists
    intro g
    have e : (fun p : X × X => f p.1 = f (g.val • p.1)) =
        fun p => ∃ i, f p.1 = i ∧ f (g.val • p.1) = i := by
      funext p
      exact propext ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,h'⟩ => h.trans h'.symm⟩
    have mg : Measurable fun p : X × X => g.val • p.1 := (measurable_const_smul g.val).comp measurable_fst
    refine Measurable.and ?_ (ih.comp (mg.prodMk measurable_snd))
    change Measurable fun p : X × X => f p.1 = f (g.val • p.1)
    rw [e]
    exact Measurable.exists fun i => ((b i).comp measurable_fst).and ((b i).comp mg)

def components (b : ∀ i, Measurable fun x => f x = i) : Part X where
  r := D.joined s f
  iseqv := D.joined_equiv s f
  test := Measurable.exists fun k => D.measurable_walk s f b k

/-- Move each vertex to the cover element with its assigned index.
Adjacent vertices have the same moved label, so the endpoints do too. -/
theorem diameter (b : ∀ i, Measurable fun x => f x = i) {h : ℕ}
    (C : D.Cover X m (2*h+s)) (close : ∀ x, ∃ y, C.U (f x) y ∧ D.Near h x y) :
    D.Bounded (D.components s f b) (C.d+2*h) := by
  choose p hp d using close
  rintro x y ⟨k,hk⟩
  have path : f x = f y ∧ C.label (f x) (p x) = C.label (f y) (p y) := by
    induction k generalizing x with
    | zero =>
      change x = y at hk
      rw [hk]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨g,eq,a⟩ := hk
      obtain ⟨e,l⟩ := ih _ a
      have edge : D.Near s x (g.val • x) := ⟨_,g.prop,rfl⟩
      have step := ((d x).symm.trans edge).trans (d _)
      have keep := C.keep (f x) _ _ (hp x) (by rw [eq];exact hp _)
        (step.mono (by omega))
      refine ⟨eq.trans e,?_⟩
      exact keep.trans (by rw [eq];exact l)
  have hit := C.small (f x) (p x) (p y) (hp _) (by rw [path.1];exact hp _)
    (by rw [path.2,path.1])
  exact (((d x).trans hit).trans (d y).symm).mono (by omega)

end Balls
end FiniteSeries
