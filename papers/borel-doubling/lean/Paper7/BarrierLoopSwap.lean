import Paper7.GreedyInvolutions

/-! # Paper 7 §4.3. Local exchanges in a tagged Borel rule

We work with the inverse rule, which has n+1 slots at each tail.
The exchanges below act on these slots, so they preserve bijectivity
and Borel measurability of both directions.
-/

noncomputable section

open Classical Function Set Paper7.Threshold Paper7.Ordering

namespace Paper7.Arrows

variable {n : ℕ} {X : Type} [MeasurableSpace X]

/-- At most one step in the undirected graph of the original rule. -/
def Hop (u : Rule X n) (x y : X) : Prop :=
  x = y ∨ ∃ a : E X n, (a.1 = x ∧ (u a).1 = y) ∨ (a.1 = y ∧ (u a).1 = x)

theorem Hop.symm {u : Rule X n} {x y : X} : Hop u x y → Hop u y x := by
  rintro (e|⟨a,h⟩)
  · exact .inl e.symm
  · exact .inr ⟨a,h.symm⟩

variable {u : Rule X n}

theorem Painting.hop (p : Painting u) (d : Palette n) (x : X) : Hop u x (p.flip d x) := by
  rcases p.cases_flip d x with h|⟨a,b,_,hx,hy⟩
  · exact .inl h.symm
  · refine .inr ⟨a,?_⟩
    cases b
    · exact .inl ⟨hx,hy⟩
    · exact .inr ⟨hy,hx⟩

namespace Loops

def target (v : Rule X n) (x : X) (i : Fin (n+1)) := (v.symm (x,i)).1

theorem measurable_target (v : Rule X n) (i : Fin (n+1)) :
    Measurable (fun x => target v x i) :=
  v.symm.measurable.fst.comp (measurable_id.prodMk measurable_const)

theorem hop_target (v : Rule X n) (x : X) (i : Fin (n+1)) : Hop v x (target v x i) :=
  .inr ⟨v.symm (x,i),.inr ⟨rfl,by rw [v.apply_symm_apply]⟩⟩

/-- At most n distinct slots anywhere can target a prescribed vertex. -/
theorem spare (v : Rule X n) (x y : X) : ∃ i, target v x i ≠ y := by
  by_contra! hall
  have inj : Injective (fun i : Fin (n+1) => (v.symm (x,i)).2) := by
    intro i j h
    have eq : v.symm (x,i) = v.symm (x,j) := Prod.ext ((hall i).trans (hall j).symm) h
    exact congrArg Prod.snd (v.symm.injective eq)
  have le := Fintype.card_le_of_injective _ inj
  simp at le

theorem has_move (p : Painting u) (x : X) : ∃ d, p.flip d x ≠ x := by
  obtain ⟨i,hi⟩ := spare u x x
  let a := u.symm (x,i)
  have h : p.flip (p.col a) (u a).1 = a.1 := p.swaps a true
  have ht : (u a).1 = x := by simp [a]
  rw [ht] at h
  exact ⟨_,h.trans_ne hi⟩

variable (f : X → X) (P : X → Prop) (i : Fin (n+1)) (j : X → Fin (n+1))

def exchange (a : E X (n+1)) : E X (n+1) :=
  if P a.1 ∧ a.2 = i then (f a.1,j a.1)
  else if P (f a.1) ∧ a.2 = j (f a.1) then (f a.1,i)
  else a

/-- Adjacent sources can both be selected, provided a common selected
slot is exchanged with the same slot in the other direction. -/
def Compatible : Prop := ∀ x, P x → P (f x) → j x = i → j (f x) = i

omit [MeasurableSpace X] in
theorem exchange_invol (hf : Involutive f) (hc : Compatible f P i j) :
    Involutive (exchange f P i j) := by
  rintro ⟨x,k⟩
  by_cases h : P x ∧ k = i
  · have e : exchange f P i j (x,k) = (f x,j x) := ite_eq_left h
    rw [e]
    simp only [exchange,hf x,h.left,true_and,ite_true]
    split
    · rename_i sel
      rw [hc x h.left sel.1 sel.2,h.2]
    · rw [h.2]
  by_cases h' : P (f x) ∧ k = j (f x)
  · have e : exchange f P i j (x,k) = (f x,i) := (ite_eq_right h).trans (ite_eq_left h')
    rw [e]
    simp [exchange,h'.1,h'.2,hf x]
  have e : exchange f P i j (x,k) = (x,k) := (ite_eq_right h).trans (ite_eq_right h')
  exact (congrArg (exchange f P i j) e).trans e

theorem measurable_exchange (mf : Measurable f) (mp : MeasurableSet {x | P x})
    (mj : Measurable j) : Measurable (exchange f P i j) := by
  have h₁ : MeasurableSet {a : E X (n+1) | P a.1 ∧ a.2 = i} :=
    (mp.preimage measurable_fst).inter (measurable_snd (measurableSet_singleton i))
  have h₂ : MeasurableSet {a : E X (n+1) | P (f a.1) ∧ a.2 = j (f a.1)} :=
    (mp.preimage (mf.comp measurable_fst)).inter
      (measurableSet_eq_fun measurable_snd ((mj.comp mf).comp measurable_fst))
  exact ((mf.comp measurable_fst).prodMk (mj.comp measurable_fst)).ite h₁
    (((mf.comp measurable_fst).prodMk measurable_const).ite h₂ measurable_id)

theorem redirect (v : Rule X n) (hf : Involutive f) (hc : Compatible f P i j)
    (mf : Measurable f) (mp : MeasurableSet {x | P x}) (mj : Measurable j) :
    ∃ w : Rule X n,
      (∀ x, P x → target w x i = target v (f x) (j x)) ∧
      (∀ x k, target w x k = target v x k ∨
        (P x ∧ k = i ∧ target w x k = target v (f x) (j x)) ∨
        (P (f x) ∧ k = j (f x) ∧ target w x k = target v (f x) i)) := by
  let e := exchange f P i j
  have inv := exchange_invol f P i j hf hc
  have m := measurable_exchange f P i j mf mp mj
  let a : E X (n+1) ≃ᵐ E X (n+1) := ⟨⟨e,e,inv,inv⟩,m,m⟩
  refine ⟨v.trans a,?_,?_⟩
  · intro x h
    change (v.symm (exchange f P i j (x,i))).1 = _
    simp [exchange,h,target]
  · intro x k
    change (v.symm (exchange f P i j (x,k))).1 = _ ∨
      (P x ∧ k = i ∧ (v.symm (exchange f P i j (x,k))).1 = _) ∨
      (P (f x) ∧ k = j (f x) ∧ (v.symm (exchange f P i j (x,k))).1 = _)
    by_cases a : P x ∧ k = i
    · exact .inr (.inl ⟨a.1,a.2,by rw [exchange,ite_eq_left a]; rfl⟩)
    by_cases b : P (f x) ∧ k = j (f x)
    · exact .inr (.inr ⟨b.1,b.2,by rw [exchange,ite_eq_right a,ite_eq_left b]; rfl⟩)
    exact .inl (by rw [exchange,ite_eq_right a,ite_eq_right b]; rfl)

end Loops
end Paper7.Arrows
