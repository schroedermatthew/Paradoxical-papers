import Paper7.FineCutRoutes
import Paper7.TreeRadius
import Paper7.OrderSites

/-! # Paper 7 §13.1. Choosing and counting the actual words of an injection

A move word acts as a group product from right to left. The flow counts
the same word in travel order. Reversing the list when building the
routes reconciles these two conventions without increasing the radius.
-/

noncomputable section
open Classical Function Set Paper7.Threshold Paper7.Barrier Paper2.EdgeGame
open Paper7.Arrays.Example (Γ T)
open Paper2.Marks (walk)

namespace Paper7.TreeGame.Fine
variable {n r : ℕ}

abbrev Word (n r : ℕ) := {w : List (Palette n) // w.length ≤ r}

scoped instance words (n r : ℕ) : Fintype (Word n r) :=
  (List.finite_length_le (Palette n) r).fintype

/-- A Borel partition by words of the given radius. Different words
are allowed to implement the same move at a point. -/
structure Choice (n r : ℕ) {Y : Type} [MeasurableSpace Y] [MulAction (Γ n) Y] (f : Y → Y) where
  w : Y → Word n r
  borel : ∀ a, MeasurableSet {x | w x = a}
  move : ∀ x, ((w x).val.map generator).prod • x = f x

theorem choose_words {Y : Type} [MeasurableSpace Y] [MeasurableEq Y]
    [MulAction (Γ n) Y] (act : ∀ g : Γ n, Measurable (fun x : Y => g • x))
    (f : Y → Y) (mf : Measurable f)
    (h : ∀ x, ∃ w : List (Palette n), w.length ≤ r ∧ (w.map generator).prod • x = f x) :
    Nonempty (Choice n r f) := by
  let : Nonempty (Word n r) := ⟨⟨[],by simp⟩⟩
  obtain ⟨w,hm,he⟩ := Ordering.finite_choice
    (fun x (a : Word n r) => (a.val.map generator).prod • x = f x)
    (fun a => measurableSet_eq_fun (act _) mf) (fun x => by
      obtain ⟨w,hw,e⟩ := h x
      exact ⟨⟨w,hw⟩,e⟩)
  exact ⟨w,hm,he⟩

theorem undo (w : List (Palette n)) (x : X n) :
    (w.map generator).prod • walk turn w.reverse x = x := by
  induction w generalizing x with
  | nil => simp [← smul_word]
  | cons i w ih =>
    have h : walk turn (i::w).reverse x = walk turn w.reverse (turn i x) := by
      simp [← smul_word,List.reverse_cons,mul_smul]
    rw [h,List.map_cons,List.prod_cons,mul_smul,ih,generator_turn,invol]

namespace Choice
variable {f : X n → X n} (s : Choice n r f)

def routes : Routes n (Word n r) where
  word a := a.val.reverse
  src a x := if s.w x = a then 1 else 0
  bit _ _ := by split <;> omega
  borel a := measurable_const.ite (s.borel a) measurable_const

theorem one_start (x : X n) : s.routes.departures x = 1 := by
  simp [Routes.departures,routes]

theorem at_most_one_end (hi : Injective f) (x : X n) : s.routes.arrivals x ≤ 1 := by
  have end_at (a : Word n r) (ha : s.w (walk turn a.val.reverse x) = a) :
      f (walk turn a.val.reverse x) = x := by
    rw [← s.move,ha,undo]
  let A := Finset.univ.filter fun a : Word n r => s.w (walk turn a.val.reverse x) = a
  have le : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have h := (Finset.mem_filter.mp ha).2
    have k := (Finset.mem_filter.mp hb).2
    have e := hi ((end_at a h).trans (end_at b k).symm)
    exact h.symm.trans ((congrArg s.w e).trans k)
  have e : s.routes.arrivals x = (A.card : ℤ) := by
    simp only [Routes.arrivals,routes,ends_at,Finset.sum_boole,A]
  rw [e]
  exact_mod_cast le

/-- Any Borel choice of move words gives the §13.1 conclusions with
the original common length bound r. -/
theorem profile [NeZero n] (hn : 2 ≤ n) (hi : Injective f) :
    ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower (s.routes.game t) c (b t c) ∧ Upper (s.routes.game t) c (b t c)) ∧
      FineCut r b := by
  apply s.routes.fine_cutoffs hn _ (s.at_most_one_end hi) s.one_start
  intro a
  simpa [routes] using a.property

end Choice

theorem rooted [NeZero n] (hn : 2 ≤ n) (f : X n → X n) (mf : Measurable f)
    (hi : Injective f)
    (h : ∀ x, ∃ w : List (Palette n), w.length ≤ r ∧ (w.map generator).prod • x = f x) :
    ∃ s : Choice n r f, ∃! b : ℤ → Palette n → ℤ,
      (∀ t c, Lower (s.routes.game t) c (b t c) ∧ Upper (s.routes.game t) c (b t c)) ∧
      FineCut r b := by
  obtain ⟨s⟩ := choose_words (fun g => (continuous_const_smul g).measurable) f mf h
  exact ⟨s,s.profile hn hi⟩

end Paper7.TreeGame.Fine
