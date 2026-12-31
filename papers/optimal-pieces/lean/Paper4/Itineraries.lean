import Paper4.Words

/-!
# Paper 4: itineraries (Section 13.4, Lemma 21)
-/

namespace Paper4

open Topology

variable {κ X : Type*} [MulAction (FreeGroup κ) X] {P : κ × Bool → Set X}

open Classical in
/-- The letter of the set that contains the point, `none` if no set contains it. -/
noncomputable def letterAt (P : κ × Bool → Set X) (x : X) : Option (κ × Bool) :=
  if h : ∃ l, x ∈ P l then some h.choose else none

/-- The next point: `t⁻¹ • x` for `x ∈ P t`. A point outside all the sets stays where it is. -/
noncomputable def step (P : κ × Bool → Set X) (x : X) : X :=
  match letterAt P x with
  | some l => (FreeGroup.mk [l])⁻¹ • x
  | none => x

variable (hdisj : ∀ x l l', x ∈ P l → x ∈ P l' → l = l')

include hdisj

theorem letterAt_eq_some {x : X} {l : κ × Bool} : letterAt P x = some l ↔ x ∈ P l := by
  unfold letterAt
  constructor
  · intro h
    by_cases h1 : ∃ l, x ∈ P l
    · rw [dif_pos h1] at h
      rw [← Option.some.inj h]
      exact h1.choose_spec
    · rw [dif_neg h1] at h
      exact absurd h (by simp)
  · intro h
    have h1 : ∃ l, x ∈ P l := ⟨l, h⟩
    rw [dif_pos h1, hdisj x _ _ h1.choose_spec h]

theorem step_of_mem {x : X} {l : κ × Bool} (h : x ∈ P l) : step P x = (FreeGroup.mk [l])⁻¹ • x := by
  unfold step
  rw [(letterAt_eq_some hdisj).2 h]

omit hdisj in
theorem letterAt_eq_none {x : X} : letterAt P x = none ↔ ∀ l, x ∉ P l := by
  unfold letterAt
  by_cases h1 : ∃ l, x ∈ P l
  · rw [dif_pos h1]
    exact iff_of_false (by simp) fun h => h1.elim h
  · rw [dif_neg h1]
    exact iff_of_true rfl fun l hl => h1 ⟨l, hl⟩

omit hdisj in
theorem step_of_none {x : X} (h : letterAt P x = none) : step P x = x := by
  unfold step
  rw [h]

variable (h49 : ∀ l x, x ∈ P l ↔ (FreeGroup.mk [l])⁻¹ • x ∉ P (bar l))

include h49

/-- **The itinerary** of a point: the letters of the successive points. By (97) a letter is never followed by
its inverse. -/
noncomputable def itinerary (x : X) : Word κ :=
  ⟨fun n => letterAt P ((step P)^[n] x), fun n => by
    change (letterAt P ((step P)^[n] x) = none → letterAt P ((step P)^[n + 1] x) = none) ∧
      ∀ l, letterAt P ((step P)^[n] x) = some l → letterAt P ((step P)^[n + 1] x) ≠ some (bar l)
    rw [Function.iterate_succ_apply']
    refine ⟨fun h => by rw [step_of_none h]; exact h, fun l h h1 => ?_⟩
    rw [letterAt_eq_some hdisj] at h h1
    rw [step_of_mem hdisj h] at h1
    exact (h49 l _).1 h h1⟩

omit h49 in
theorem continuous_step [Finite κ] [TopologicalSpace X] [ContinuousConstSMul (FreeGroup κ) X]
    (hP : ∀ l, IsClopen (P l)) : Continuous (step P) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases h : letterAt P x with _ | l
  · have h1 : IsOpen (⋃ l, P l)ᶜ := (isClosed_iUnion_of_finite fun l => (hP l).1).isOpen_compl
    have h2 : x ∈ (⋃ l, P l)ᶜ := by
      rw [Set.mem_compl_iff, Set.mem_iUnion]
      rintro ⟨l, hl⟩
      exact letterAt_eq_none.1 h l hl
    refine continuousAt_id.congr ?_
    filter_upwards [h1.mem_nhds h2] with y hy
    exact (step_of_none (letterAt_eq_none.2 fun l hl => hy (Set.mem_iUnion.2 ⟨l, hl⟩))).symm
  · rw [letterAt_eq_some hdisj] at h
    refine (continuous_const_smul (FreeGroup.mk [l])⁻¹).continuousAt.congr ?_
    filter_upwards [(hP l).2.mem_nhds h] with y hy
    exact (step_of_mem hdisj hy).symm

omit h49 in
theorem isOpen_letterAt [Finite κ] [TopologicalSpace X] (hP : ∀ l, IsClopen (P l)) (a : Option (κ × Bool)) :
    IsOpen {x | letterAt P x = a} := by
  rcases a with _ | l
  · have h1 : {x | letterAt P x = none} = (⋃ l, P l)ᶜ := by
      ext x
      simp [letterAt_eq_none]
    rw [h1]
    exact (isClosed_iUnion_of_finite fun l => (hP l).1).isOpen_compl
  · have h1 : {x | letterAt P x = some l} = P l := Set.ext fun x => letterAt_eq_some hdisj
    rw [h1]
    exact (hP l).2

/-- **Lemma 21 (itineraries).** A free group of finite rank acts by homeomorphisms on `X`. For each letter `t`
let `P t` be a clopen set. Suppose that these sets are pairwise disjoint and that `X = P t ⊔ t • P t⁻¹` for each
letter `t`. Then there is a continuous equivariant map to the finite and infinite reduced words. The
word of `x` begins with `t` if `x ∈ P t`, and it is empty if `x` lies in none of the sets. -/
theorem lemma21 [Finite κ] [TopologicalSpace X] [ContinuousConstSMul (FreeGroup κ) X]
    (hP : ∀ l, IsClopen (P l)) :
    ∃ φ : X → Word κ, Continuous φ ∧ (∀ (g : FreeGroup κ) x, φ (g • x) = g • φ x) ∧ (∀ l x, x ∈ P l → φ x 0 = some l) ∧
      ∀ x, (∀ l, x ∉ P l) → φ x = Word.empty := by
  refine ⟨itinerary hdisj h49, ?_, Word.smul_eq_of_letters fun l x => ?_, fun l x hx => ?_, fun x hx => ?_⟩
  · rw [Word.continuous_iff]
    intro n a
    exact (isOpen_letterAt hdisj hP a).preimage ((continuous_step hdisj hP).iterate n)
  · rw [Word.smul_letter]
    by_cases hx : x ∈ P (bar l)
    · -- the point after `x` is `t • x`
      have h1 : itinerary hdisj h49 x 0 = some (bar l) := (letterAt_eq_some hdisj).2 hx
      rw [Word.push_of_eq h1]
      refine Word.ext fun n => ?_
      change letterAt P ((step P)^[n] _) = letterAt P ((step P)^[n + 1] x)
      rw [Function.iterate_succ_apply, step_of_mem hdisj hx, mk_bar, inv_inv]
    · -- the point after `t • x` is `x`
      have h1 : itinerary hdisj h49 x 0 ≠ some (bar l) := fun h => hx ((letterAt_eq_some hdisj).1 h)
      have h2 : FreeGroup.mk [l] • x ∈ P l := (h49 l _).2 (by rwa [inv_smul_smul])
      rw [Word.push_of_ne h1]
      refine Word.ext fun n => ?_
      cases n with
      | zero => exact (letterAt_eq_some hdisj).2 h2
      | succ n =>
        change letterAt P ((step P)^[n + 1] _) = letterAt P ((step P)^[n] x)
        rw [Function.iterate_succ_apply, step_of_mem hdisj h2, inv_smul_smul]
  · exact (letterAt_eq_some hdisj).2 hx
  · have h1 : letterAt P x = none := letterAt_eq_none.2 hx
    refine Word.ext fun n => ?_
    change letterAt P ((step P)^[n] x) = none
    rw [Function.iterate_fixed (step_of_none h1), h1]

omit h49 in
/-- **Ping-pong.** A reduced word sends a point outside `P (last letter)⁻¹` into the set of its first
letter. -/
theorem pingpong (h50 : ∀ l x, x ∉ P (bar l) → FreeGroup.mk [l] • x ∈ P l) :
    ∀ (L : List (κ × Bool)) (l : κ × Bool), FreeGroup.IsReduced (l :: L) →
      ∀ x, x ∉ P (bar ((l :: L).getLast (List.cons_ne_nil _ _))) → FreeGroup.mk (l :: L) • x ∈ P l := by
  intro L
  induction L with
  | nil =>
    intro l _ x hx
    exact h50 l x hx
  | cons l' L ih =>
    intro l hL x hx
    have h1 : FreeGroup.mk (l :: l' :: L) = FreeGroup.mk [l] * FreeGroup.mk (l' :: L) := by simp
    rw [h1, mul_smul]
    replace hL : (l.1 = l'.1 → l.2 = l'.2) ∧ FreeGroup.IsReduced (l' :: L) := by
      unfold FreeGroup.IsReduced at hL ⊢
      exact List.isChain_cons_cons.1 hL
    have h2 := ih l' hL.2 x (by simpa using hx)
    refine h50 l _ fun h3 => ?_
    have h4 := hdisj _ _ _ h2 h3
    have h5 := hL.1 (by rw [h4]; rfl)
    rw [h4] at h5
    simp [bar] at h5

end Paper4
