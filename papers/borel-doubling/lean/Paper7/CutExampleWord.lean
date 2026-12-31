import Paper7.TreeTerminal

/-! # Paper 7, §13.1. Cutoff scores do not depend on the word representative

The packing construction chooses a word for each group element. To compare
this choice with the single generator, fix an edge at its head and carry
both the retained starts and its signed score. Crossing one generator twice
acts as the identity on this pair. Thus the calculation factors through
the free product. This also handles arbitrary repetitions in the chosen word.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Function Set
open Paper7.Arrays.Example (Γ Factor step step_mul_self gen)
namespace Paper7.TreeGame.CutExample
variable {n : ℕ}

private theorem reverse_height (c : Palette n) (y : X n) :
    delta c (turn c y) = -delta c y := by
  unfold delta
  simp only [← linked y,← linked' y]
  by_cases h : c ∈ (star y).inc
  · simp [h]
    exact (star y).unique h
  · by_cases k : c ∈ (star y).out <;> simp [h,k]

private abbrev State (n : ℕ) := (ℤ → X n → ℤ) × ℤ

private def update (t : ℤ) (i : Palette n) (x : X n) (c : Palette n)
    (s : State n) : State n :=
  (fun k z => s.1 (k - delta c z) (turn c z), edge c s.1 t i x + s.2)

variable {i : Palette n} {x : X n}

private theorem twice (t : ℤ) (hi : i ∈ (star x).inc) (c : Palette n) :
    Involutive (update t i x c) := by
  rintro ⟨f,z⟩
  apply Prod.ext
  · funext k y
    change f (k - delta c y - delta c (turn c y)) (turn c (turn c y)) = f k y
    rw [reverse_height,sub_neg_eq_add,sub_add_cancel,invol]
  · by_cases h : c = i
    · subst c
      have hx : delta i x = -1 := ite_eq_left hi
      simp only [update,edge,ite_true,reverse_height,hx,invol i x,neg_neg]
      rw [sub_neg_eq_add,add_sub_cancel_right]
      omega
    · simp [update,edge,h]

private def rep (t : ℤ) (hi : i ∈ (star x).inc) (c : Palette n) :
    Factor →* Equiv.Perm (State n) where
  toFun a := if a = 1 then 1 else
    ⟨update t i x c,update t i x c,twice t hi c,twice t hi c⟩
  map_one' := by simp
  map_mul' a b := by
    have cases2 : ∀ u : Factor, u = 1 ∨ u = gen := by decide
    have h : gen * gen = 1 := by decide
    have hne : gen ≠ 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp [h,hne]
    ext s : 1
    exact (twice t hi c s).symm

private def act (t : ℤ) (hi : i ∈ (star x).inc) : Γ n →* Equiv.Perm (State n) :=
  Monoid.CoprodI.lift (rep t hi)

private theorem single (t : ℤ) (hi : i ∈ (star x).inc) (c : Palette n) (s) :
    act t hi (generator c) s = update t i x c s := by
  simp [act,generator,step,Monoid.CoprodI.lift_of,rep,show gen ≠ 1 by decide]
  rfl

private theorem evaluate (t : ℤ) (hi : i ∈ (star x).inc)
    (w : List (Palette n)) (f : X n → ℤ) :
    act t hi (w.map generator).prod (starts [] (ends w f),0) =
      (starts w f,flow w f t i x) := by
  induction w generalizing f with
  | nil => simp [ends,flow]
  | cons c w ih =>
    rw [List.map_cons,List.prod_cons,map_mul,Equiv.Perm.mul_apply,ends,
      ih (f ∘ turn c),single]
    apply Prod.ext
    · funext k y
      change starts w (f ∘ turn c) (k-delta c y) (turn c y) = starts (c::w) f k y
      simp only [starts,height,comp_apply,invol c y]
      split_ifs <;> omega
    · rw [flow]
      rfl

/-- At every genuine edge, equal group words give equal cutoff flows for
each source function, including nonconstant indicator functions. -/
theorem flow_eq (w v : List (Palette n)) (e : (w.map generator).prod = (v.map generator).prod)
    (f : X n → ℤ) (t : ℤ) (hi : i ∈ (star x).inc) :
    flow w f t i x = flow v f t i x := by
  have h : ends w f = ends v f := by
    funext y
    rw [ends_at,ends_at,← smul_word,← smul_word,e]
  have eq := evaluate t hi w f
  rw [e,h,evaluate] at eq
  exact congrArg Prod.snd eq.symm

end Paper7.TreeGame.CutExample
