import Paper7.BarrierLoopSwap

/-! # Paper 7 §4.3. Removing loops at adjacent vertices

The first pass uses one original edge at a time. Whenever its endpoints
both carry loops, exchange the targets of the two selected loops.
The slots still carrying loops at the end form an independent set of
vertices. All other arrows have length at most one.
-/

noncomputable section

open Classical Function Set Paper7.Threshold

namespace Paper7.Arrows.Loops

variable {n : ℕ} {X : Type} [MeasurableSpace X] {u : Rule X n}

def Drops (v w : Rule X n) : Prop := ∀ x i, target w x i = x → target v x i = x

def Short (u v : Rule X n) : Prop := ∀ x i, Hop u x (target v x i)

def HasLoop (v : Rule X n) (x : X) : Prop := ∃ i, target v x i = x

def Separated (p : Painting u) (A : X → Prop) : Prop :=
  ∀ x d, A x → p.flip d x ≠ x → ¬ A (p.flip d x)

variable [StandardBorelSpace X] (p : Painting u)

theorem pair (v : Rule X n) (hv : Short u v)
    (d : Palette n) (i j : Fin (n+1)) :
    ∃ w : Rule X n, Short u w ∧ Drops v w ∧
      ∀ x, p.flip d x ≠ x → target w x i = x →
        target w (p.flip d x) j ≠ p.flip d x := by
  let f := p.flip d
  have mf : Measurable f := p.measurable_flip d
  have inv : Involutive f := p.involution d
  let P (x : X) := f x ≠ x ∧ target v x i = x ∧ target v (f x) j = f x
  have mp : MeasurableSet {x | P x} :=
    (measurableSet_eq_fun mf measurable_id).compl.inter
      ((measurableSet_eq_fun (measurable_target v i) measurable_id).inter
        (measurableSet_eq_fun ((measurable_target v j).comp mf) mf))
  obtain ⟨w,swap,cases⟩ := redirect f P i (fun _ => j) v inv
    (fun _ _ _ h => h) mf mp measurable_const
  have changed (x k) : target w x k = target v x k ∨
      (f x ≠ x ∧ target w x k = f x) := by
    rcases cases x k with e | ⟨h,_,e⟩ | ⟨h,_,e⟩
    · exact .inl e
    · exact .inr ⟨h.1,e.trans h.2.2⟩
    · exact .inr ⟨fun he => h.1 (congrArg f he),e.trans h.2.1⟩
  have drops : Drops v w := by
    intro x k eq
    rcases changed x k with e|⟨ne,e⟩
    · exact e.symm.trans eq
    · exact (ne (e.symm.trans eq)).elim
  refine ⟨w,?_,drops,?_⟩
  · intro x k
    rcases changed x k with e|⟨_,e⟩
    · rw [e]
      exact hv x k
    · rw [e]
      exact p.hop d x
  · intro x ne a b
    have hp : P x := ⟨ne,drops _ _ a,drops _ _ b⟩
    exact ne (hp.2.2.symm.trans ((swap x hp).symm.trans a))

abbrev Test (n : ℕ) := Palette n × Fin (n+1) × Fin (n+1)

theorem pass (s : Finset (Test n)) :
    ∃ v : Rule X n, Short u v ∧
      ∀ t ∈ s, ∀ x, p.flip t.1 x ≠ x → target v x t.2.1 = x →
        target v (p.flip t.1 x) t.2.2 ≠ p.flip t.1 x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨u,hop_target u,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨v,hv,old⟩ := ih
    obtain ⟨w,hw,drop,add⟩ := pair p v hv t.1 t.2.1 t.2.2
    refine ⟨w,hw,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact add
    · intro x ne hx hy
      exact old b h x ne (drop _ _ hx) (drop _ _ hy)

theorem separate : ∃ v : Rule X n, Short u v ∧ Separated p (HasLoop v) := by
  obtain ⟨v,hv,test⟩ := pass p Finset.univ
  refine ⟨v,hv,?_⟩
  rintro x d ⟨i,hi⟩ ne ⟨j,hj⟩
  exact test (d,i,j) (Finset.mem_univ _) x ne hi hj

end Paper7.Arrows.Loops
