import Paper7.StoneAugmentChange

/-! # Stone comparison. Simultaneous changes along finite walks

Select a port from each nonempty menu. The predecessor of a reached
vertex is forced by its old choice, so the same vertex cannot occur
at two different depths, even on walks from different origins.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)
    (s : V → Option (Fin 3)) (b : Bool) (d : ℕ)

def Menu : ℕ → V → Fin 3 → Prop
  | 0, x, i => s x ≠ some i ∧ ¬P.Taken s x i ∧ P.bit x i = b
  | r+1, x, i => s x ≠ some i ∧ P.Taken s x i ∧ P.Way s b r (P.dst x i)

theorem way_menu (x : V) : P.Way s b d x ↔ ∃ i, P.Menu s b d x i := by
  cases d <;> simp only [Way,Menu]

def pick {I : Type} [Inhabited I] (A : I → Prop) : I :=
  if h : ∃ i, A i then h.choose else default

theorem picked {I : Type} [Inhabited I] {A : I → Prop} (h : ∃ i, A i) : A (pick A) := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

def offer (x : V) := pick (P.Menu s b d x)

theorem offer_mem {x : V} (h : P.Way s b d x) : P.Menu s b d x (P.offer s b d x) :=
  picked ((P.way_menu s b d x).mp h)

/-- Mark the chosen walks by distance from their unmatched origin. -/
def Mark : ℕ → V → Prop
  | 0, x => s x = none ∧ P.Way s b d x
  | k+1, x => ∃ i, s x = some i ∧ P.link x i = true ∧
      Mark k (P.dst x i) ∧ P.offer s b (d-k) (P.dst x i) = P.rev x i

def selected (x : V) (k : Fin (d+1)) := P.Mark s b d k x

/-- Select the new port if marked and otherwise keep the old one. -/
def update (x : V) : Option (Fin 3) :=
  let H := P.selected s b d x
  if ∃ i, H i then some (P.offer s b (d-(pick H).val) x) else s x

namespace Mark
variable {P s b d} {x : V} {k l : ℕ}

theorem unique (p : P.Mark s b d k x) (q : P.Mark s b d l x) : k = l := by
  induction k generalizing l x with
  | zero =>
    cases l with
    | zero => rfl
    | succ l =>
      rw [Mark] at p
      rw [Mark] at q
      obtain ⟨i,e,_⟩ := q
      simp [p.1] at e
  | succ k ih =>
    rw [Mark] at p
    obtain ⟨i,e,_,pk,_⟩ := p
    cases l with
    | zero => simp [Mark,e] at q
    | succ l =>
      rw [Mark] at q
      obtain ⟨j,ej,_,ql,_⟩ := q
      obtain rfl := Option.some.inj (e.symm.trans ej)
      exact congrArg Nat.succ (ih pk ql)

theorem chosen (p : P.Mark s b d k x) (le : k ≤ d) :
    P.update s b d x = some (P.offer s b (d-k) x) := by
  have h : ∃ i, P.selected s b d x i := ⟨⟨k,by omega⟩,p⟩
  have eq := p.unique (show P.Mark s b d (pick (P.selected s b d x)).val x from picked h)
  simp only [update,ite_eq_left h,← eq]

theorem suffix (p : P.Mark s b d k x) (le : k ≤ d) : P.Way s b (d-k) x := by
  induction k generalizing x with
  | zero => rw [Mark] at p; exact p.2
  | succ k ih =>
    rw [Mark] at p
    obtain ⟨i,_,h,mark,choice⟩ := p
    have a := P.offer_mem s b _ (ih mark (by omega))
    rw [choice,show d-k = (d-(k+1))+1 by omega,Menu,P.back _ _ h] at a
    exact a.2.2

theorem changes (p : P.Mark s b d k x) (le : k ≤ d) : s x ≠ P.update s b d x := by
  rw [p.chosen le]
  have a := P.offer_mem s b _ (p.suffix le)
  cases h : d-k <;> rw [h,Menu] at a <;> exact a.1

theorem onward (p : P.Mark s b d k x)
    {i : Fin 3} (eq : P.offer s b (d-k) x = i) (h : P.Taken s x i) :
    P.Mark s b d (k+1) (P.dst x i) := by
  rw [Mark]
  refine ⟨P.rev x i,h.2,P.linked _ _ h.1,?_,?_⟩
  · rwa [P.back _ _ h.1]
  · rw [P.back _ _ h.1,P.flip _ _ h.1,eq]

end Mark
end Paper7.Stone.Ports