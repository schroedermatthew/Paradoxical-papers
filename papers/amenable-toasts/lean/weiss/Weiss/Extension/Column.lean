import Weiss.Extension.Count
import FOne.Word

/-! # Copying or assigning a fresh center in one column

Each ticket comes with a Borel proposal for the whole space. All tickets
work at an old member and preserve its old center. For a fixed ticket,
proposals at adjacent points agree whenever the ticket works at both.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss.Extension

variable {G X : Type*} [Group G] [MulAction G X] {S D F : Finset G}
  {n : ℕ} {A : X → Prop} {p : X → Fin n → X}

/-- The word ball of radius `t` around `x` contains an old member. -/
def hit (S : Finset G) (A : X → Prop) (x : X) (t : ℕ) : Prop :=
  ∃ y, WordLE S t x y ∧ A y

/-- A menu index fails if its center changes on the closed neighborhood. -/
def bad (S : Finset G) (p : X → Fin n → X) (x : X) (j : Fin n) : Prop :=
  ∃ y, Adj S x y ∧ p x j ≠ p y j

/-- The ticket works at this site for the given column and menu. -/
def ready (S : Finset G) (A : X → Prop) (p : X → Fin n → X) (x : X) (a : Ticket n) : Prop :=
  accepts (hit S A x) (bad S p x) a

theorem hit_mono (hs : SymmMoves S) (A : X → Prop) (x : X) : Monotone (hit S A x) := by
  rintro t u htu ⟨y, hxy, hy⟩
  exact ⟨y, hxy.mono hs htu, hy⟩

private theorem across (hs : SymmMoves S) {x y : X} {t : ℕ}
    (h : WordLE S 1 x y) (hx : hit S A x t) : hit S A y (t + 1) := by
  obtain ⟨z, hxz, hz⟩ := hx
  exact ⟨z, (Nat.add_comm 1 t) ▸ (h.symm hs).trans hxz, hz⟩

variable [MeasurableSpace X]

theorem measurable_hit (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G)
    (hA : MeasurableSet {x | A x}) (t : ℕ) :
    MeasurableSet {x | hit S A x t} := by
  have he : {x | hit S A x t} = ⋃ g ∈ S ^ t, {x | A (g • x)} := by
    ext x
    simp [hit, WordLE, Adj]
  rw [he]
  exact (S ^ t).measurableSet_biUnion fun g _ => hA.preimage (hm g)

theorem measurable_ready [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G)
    (hA : MeasurableSet {x | A x}) (hp : ∀ j, Measurable (fun x => p x j)) (a : Ticket n) :
    MeasurableSet {x | ready S A p x a} := by
  have he : {x | bad S p x a.2} =
      ⋃ g ∈ S, {x | p x a.2 ≠ p (g • x) a.2} := by
    ext x
    simp [bad, Adj]
  have hb : MeasurableSet {x | bad S p x a.2} := by
    rw [he]
    exact S.measurableSet_biUnion fun g _ =>
      (measurableSet_eq_fun (hp a.2) ((hp a.2).comp (hm g))).compl
  exact (measurable_hit hm S hA a.1.val).union
    ((measurable_hit hm S hA (a.1.val + 1)).compl.inter hb.compl)

/-- First available old member among finitely many moves, with the
identity map as a default when no move works. -/
private theorem select_old (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hA : MeasurableSet {x | A x}) (U : Finset G) :
    ∃ r : X → X, Measurable r ∧
      ∀ x, (∃ y, Adj U x y ∧ A y) → Adj U x (r x) ∧ A (r x) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨id, measurable_id, ?_⟩
    rintro x ⟨y, ⟨g, hg, _⟩, _⟩
    exact (notMem_empty g hg).elim
  | @insert g U _ ih =>
    obtain ⟨r, hr, hs⟩ := ih
    refine ⟨fun x => if A (g • x) then g • x else r x,
      Measurable.ite (hA.preimage (hm g)) (hm g) hr, ?_⟩
    rintro x ⟨y, ⟨a, ha, rfl⟩, hy⟩
    by_cases h : A (g • x)
    · simp only [if_pos h]
      exact ⟨⟨g, mem_insert_self _ _, rfl⟩, h⟩
    · simp only [if_neg h]
      have ha' : a ∈ U := (mem_insert.mp ha).resolve_left (fun e => h (e ▸ hy))
      obtain ⟨⟨b, hb, he⟩, hA'⟩ := hs x ⟨a • x, ⟨a, ha', rfl⟩, hy⟩
      exact ⟨⟨b, mem_insert_of_mem hb, he⟩, hA'⟩

/-- Proposals for one column, simultaneously for all thresholds and menu
indices. Old members can use any ticket, even if their neighbors received
different tickets. -/
theorem proposals (hm : ∀ g : G, Measurable (fun x : X => g • x)) (hs : SymmMoves S)
    (hp : ∀ j, Measurable (fun x => p x j)) (hF : ∀ x j, Adj F x (p x j))
    {z : X → X} (hA : MeasurableSet {x | A x}) (hz : Measurable z)
    (hD : ∀ x, A x → Adj D x (z x))
    (hedge : ∀ x y, Adj (S ^ 8) x y → A x → A y → z x = z y) :
    ∃ w : Ticket n → X → X,
      (∀ a, Measurable (w a)) ∧
      (∀ a x, A x → ready S A p x a ∧ w a x = z x) ∧
      (∀ a x, ready S A p x a → Adj (D * S ^ 3 ∪ F) x (w a x)) ∧
      ∀ a x y, Adj S x y → ready S A p x a → ready S A p y a → w a x = w a y := by
  choose r hmr hr using fun t : Fin 4 => select_old hm hA (S ^ t.val)
  let w (a : Ticket n) (x : X) := if hit S A x a.1.val then z (r a.1 x) else p x a.2
  have fresh (a : Ticket n) (x : X) (h : ¬ hit S A x (a.1.val + 1)) : w a x = p x a.2 :=
    if_neg (mt (hit_mono hs A x (Nat.le_succ _)) h)
  have copy (a : Ticket n) (x : X) (h : hit S A x a.1.val) :
      WordLE S 3 x (r a.1 x) ∧ A (r a.1 x) ∧ w a x = z (r a.1 x) := by
    obtain ⟨hxr, har⟩ := hr a.1 x h
    exact ⟨WordLE.mono hxr hs (Nat.le_of_lt_succ a.1.isLt), har, if_pos h⟩
  refine ⟨w, fun a => Measurable.ite (measurable_hit hm S hA a.1.val) (hz.comp (hmr a.1))
    (hp a.2), ?_, ?_, ?_⟩
  · intro a x hx
    have h : hit S A x a.1.val := ⟨x, WordLE.refl hs _ _, hx⟩
    obtain ⟨hxr, har, hw⟩ := copy a x h
    exact ⟨.inl h, hw.trans (hedge _ _ ((hxr.symm hs).mono hs (by decide)) har hx)⟩
  · rintro a x (h | ⟨h, _⟩)
    · obtain ⟨⟨g, hg, he⟩, har, hw⟩ := copy a x h
      obtain ⟨d, hd, he'⟩ := hD _ har
      refine ⟨d * g, mem_union_left _ (mul_mem_mul hd hg), ?_⟩
      rw [mul_smul, he, he', hw]
    · rw [fresh a x h]
      obtain ⟨g, hg, he⟩ := hF x a.2
      exact ⟨g, mem_union_right _ hg, he⟩
  · intro a x y hxy hx hy
    have h1 : WordLE S 1 x y := by simpa only [WordLE, pow_one] using hxy
    rcases hx with hx | ⟨hx, hpx⟩ <;> rcases hy with hy | ⟨hy, hpy⟩
    · -- The path between the two old members has length at most 3 + 1 + 3.
      obtain ⟨hxr, har, hw⟩ := copy a x hx
      obtain ⟨hyr, hbr, hw'⟩ := copy a y hy
      rw [hw, hw']
      exact hedge _ _ ((((hxr.symm hs).trans h1).trans hyr).mono hs (by decide)) har hbr
    · exact (hy (across hs h1 hx)).elim
    · exact (hx (across hs (h1.symm hs) hy)).elim
    · rw [fresh a x hx, fresh a y hy]
      exact by_contra fun h => hpx ⟨y, hxy, h⟩

end Weiss.Extension
