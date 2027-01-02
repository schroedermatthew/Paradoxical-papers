/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1, and with a weaker hypothesis. The README of this folder lists the changes. -/
import Weiss.ExtensionSpec
import Weiss.Extension.Column
import FOne.Menu

/-! # Extending partial rows at one scale

Each vacant row is offered all tuples of tickets with at least one working
column. The selection theorem charges a loss of `m / k`, in addition to
the loss of at most `m / 2 ^ C` from rejection of entire tuples. We keep
old assignments and use every working column at a selected vacancy.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss

namespace Extension

variable {X : Type*} [MeasurableSpace X] {E : X → X → Prop}
  {Q C m k b : ℕ} {D : Type} [Fintype D] [Nonempty D] [MeasurableSpace D]

private theorem filter_bound {U V : Fin Q → Prop} [DecidablePred U] [DecidablePred V]
    (hv : (univ.filter V).card ≤ b) (h : ∀ i, U i → V i) :
    (univ.filter U).card ≤ b :=
  (card_le_card (monotone_filter_right _ fun i _ => h i)).trans hv

/-- A tuple is offered at a vacant name if some column accepts its ticket. -/
def offer (V : X → Fin Q → Prop) (P : Fin Q → Fin C → X → D → Prop)
    (x : X) (i : Fin Q) (v : Fin C → D) : Prop :=
  V x i ∧ ∃ c, P i c x (v c)

/-- A name is vacant at a point if it has no occupied column there. -/
def vacant (A : Fin Q → Fin C → X → Prop) (x : X) (i : Fin Q) : Prop :=
  ¬ ∃ c, A i c x

/-- Keep the old domain and add selected points where the ticket works. -/
def active (A B R : X → Prop) (x : X) : Prop :=
  A x ∨ (B x ∧ R x)

/-- Make one coordinated selection across all columns. Only vacant
names enter the lists, so the support bound is independent of `Q`. -/
theorem pick_vacancies (hpick : ManyPick E Q m k)
    (hb : (m : ℝ) / 2 ^ C + (m : ℝ) / k ≤ (b : ℝ))
    (V : X → Fin Q → Prop) (hV : ∀ i, MeasurableSet {x | V x i})
    (hv : ∀ x, (univ.filter (V x)).card ≤ m)
    (P : Fin Q → Fin C → X → D → Prop)
    (hP : ∀ i c a, MeasurableSet {x | P i c x a})
    (hcount : ∀ x i c, 2 * (univ.filter fun a => ¬ P i c x a).card ≤ Fintype.card D) :
    ∃ (B : X → Fin Q → Prop) (u : X → Fin Q → Fin C → D),
      (∀ i, MeasurableSet {x | B x i}) ∧
      (∀ i c, Measurable (fun x => u x i c)) ∧
      (∀ x i, B x i → V x i ∧ ∃ c, P i c x (u x i c)) ∧
      (∀ x y, E x y → ∀ i, B x i → B y i → u x i = u y i) ∧
      ∀ x, (univ.filter fun i => V x i ∧ ¬ B x i).card ≤ b := by
  have hmo (i : Fin Q) (v : Fin C → D) : MeasurableSet {x | offer V P x i v} :=
    (hV i).inter (Walk.ex fun c => hP i c (v c))
  have hsupport (x : X) : (univ.filter fun i => ∃ v, offer V P x i v).card ≤ m := by
    refine filter_bound (hv x) ?_
    rintro i ⟨v, hi, _⟩
    exact hi
  obtain ⟨B, u, hB, hu, hsel, hagree, hnum⟩ := hpick (offer V P) hmo hsupport
  refine ⟨B, u, hB, ?_, hsel, hagree, ?_⟩
  · intro i c
    have h : Measurable (fun x => u x i) := measurable_to_countable' (hu i)
    exact (measurable_pi_apply c).comp h
  · intro x
    refine remaining_bound (V x) (B x) (offer V P x) (hv x)
      (fun i h => (hsel x i h).1) ?_ (hnum x) hb
    intro i hi
    have he : (univ.filter fun v => ¬ offer V P x i v) =
        (univ.filter fun v : Fin C → D => ¬ ∃ c, P i c x (v c)) := by
      ext v
      simp [offer, hi]
    rw [he]
    exact tuple_bound (fun c => P i c x) (hcount x i)

omit [Nonempty D] in
theorem measurable_eval [MeasurableSingletonClass D] {Y : Type*} [MeasurableSpace Y]
    {u : X → D} (hu : Measurable u) (f : D → X → Y) (hf : ∀ d, Measurable (f d)) :
    Measurable (fun x => f (u x) x) := by
  have h : Measurable (fun p : D × X => f p.1 p.2) := measurable_from_prod_countable_right hf
  exact h.comp (hu.prodMk measurable_id)

end Extension

open Extension

/-- One step from radius eight to radius one, with no dependence on the
number of names beyond the supplied selection principle. -/
theorem PartialRows.extend {G X : Type*} [Group G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] {S : Finset G} {Q C m k b : ℕ}
    (hrows : PartialRows (S ^ 8) X Q C m)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : FOne.Centers G X)
    (hs : FOne.SymmMoves S) (hpick : ManyPick (FOne.Adj S : X → X → Prop) Q m k)
    (hb : (m : ℝ) / 2 ^ C + (m : ℝ) / k ≤ (b : ℝ)) :
    PartialRows S X Q C b := by
  obtain ⟨D, A, z, hA, hz, hD, hedge, hv⟩ := hrows
  obtain ⟨n, hn, F, p, hp, hF, hpad⟩ := denseCenters hm ha S hs 4
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let V := vacant A
  let P (i : Fin Q) (c : Fin C) := ready S (A i c) p
  have hV (i : Fin Q) : MeasurableSet {x | V x i} := (Walk.ex (hA i)).compl
  have hP (i : Fin Q) (c : Fin C) (a : Ticket n) : MeasurableSet {x | P i c x a} :=
    measurable_ready hm S (hA i c) hp a
  have hcount (x : X) (i : Fin Q) (c : Fin C) :
      2 * (univ.filter fun a => ¬ P i c x a).card ≤ Fintype.card (Ticket n) := by
    have h : ((4 : ℕ) : ℝ) * (∑ j, ind (bad S p x j)) ≤ n := hpad x
    unfold ind at h
    rw [sum_boole, ← Nat.cast_mul] at h
    exact ticket_bound (hit_mono hs (A i c) x) (Nat.cast_le.mp h)
  have hv' (x : X) : (univ.filter (V x)).card ≤ m := filter_bound (hv x) fun _ h => h
  obtain ⟨B, u, hB, hu, hsel, hagree, hrem⟩ := pick_vacancies hpick hb V hV hv' P hP hcount
  choose w hmw hold hdisp heq using fun i c =>
    proposals hm hs hp hF (hA i c) (hz i c) (hD i c) (hedge i c)
  let A' (i : Fin Q) (c : Fin C) :=
    active (A i c) (fun x => B x i) (fun x => P i c x (u x i c))
  let z' (i : Fin Q) (c : Fin C) (x : X) := if A' i c x then w i c (u x i c) x else x
  have hmA' (i : Fin Q) (c : Fin C) : MeasurableSet {x | A' i c x} := by
    have e : {x | A' i c x} = {x | A i c x} ∪ ({x | B x i} ∩ {x | P i c x (u x i c)}) :=
      Set.ext fun _ => Iff.rfl
    rw [e]
    refine (hA i c).union ((hB i).inter ?_)
    exact measurableSet_setOfPred.mpr (measurable_eval (hu i c) (fun a x => P i c x a)
      (fun a => measurableSet_setOfPred.mp (hP i c a)))
  have works (i : Fin Q) (c : Fin C) (x : X) (hx : A' i c x) : P i c x (u x i c) :=
    Or.elim hx (fun h => (hold i c _ x h).1) And.right
  refine ⟨D * S ^ 3 ∪ F, A', z', hmA', ?_, ?_, ?_, ?_⟩
  · intro i c
    exact Measurable.ite (hmA' i c) (measurable_eval (hu i c) (w i c) (hmw i c)) measurable_id
  · intro i c x hx
    rw [show z' i c x = w i c (u x i c) x from if_pos hx]
    exact hdisp i c _ x (works i c x hx)
  · intro i c x y hxy hx hy
    simp only [z', if_pos hx, if_pos hy]
    -- An old member can use the other endpoint's ticket without changing its center.
    rcases hx with hx | ⟨hbx, hx⟩
    · obtain ⟨hx', ex⟩ := hold i c (u y i c) x hx
      rw [(hold i c (u x i c) x hx).2, ← ex]
      exact heq i c _ x y hxy hx' (works i c y hy)
    rcases hy with hy | ⟨hby, hy⟩
    · obtain ⟨hy', ey⟩ := hold i c (u x i c) y hy
      rw [(hold i c (u y i c) y hy).2, ← ey]
      exact heq i c _ x y hxy hx hy'
    · rw [hagree x y hxy i hbx hby] at hx ⊢
      exact heq i c _ x y hxy hx hy
  · intro x
    refine filter_bound (hrem x) ?_
    intro i h
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      exact h ⟨c, .inl hc⟩
    · intro hbi
      obtain ⟨c, hc⟩ := (hsel x i hbi).2
      exact h ⟨c, .inr ⟨hbi, hc⟩⟩

end Weiss
