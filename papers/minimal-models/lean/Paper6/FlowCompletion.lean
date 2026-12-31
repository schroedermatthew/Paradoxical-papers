import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Paper6.FlowAllocation

/-! # §7.1. Simultaneous Borel completion with a reserved bit

A point of X supplies the data seen at a vertex. The source of an incoming
arrow is viewed at the translated point. On a protected vertex the variable
sets and the residual are empty and zero respectively. Apply the construction
separately in each copy and layer, since extra arrows do not change layers.
-/

noncomputable section
namespace Paper6.Flow
open Finset Filter Topology

/-- Local data of a completion problem. The finite type E enumerates
possible incoming pairs of displacement and label. -/
structure Problem (X E : Type) (n : ℕ) where
  C : ℤ
  pos : 1 ≤ C
  slots : X → Finset (Fin n)
  incoming : X → Finset E
  src : E → X → X
  label : E → Fin n
  residual : X → ℤ
  inactive : ∀ x, slots x = ∅ → incoming x = ∅ ∧ residual x = 0
  room : ∀ x, (slots x).Nonempty →
    |residual x| + (incoming x).card * C + 1 ≤ (rest (slots x)).card * C

namespace Problem
variable {X E : Type} {n : ℕ} (P : Problem X E n) (bit : X → Bool)

/-- Read the current assignments with reserved slots fixed. -/
def view (f : X → Fin n → ℤ) (x : X) (i : Fin n) : ℤ :=
  readSlot (P.slots x) (bit x).toNat i (f x i)

/-- Incoming sum including the reserved bits. -/
def total (f : X → Fin n → ℤ) (x : X) : ℤ :=
  ∑ e ∈ P.incoming x, f (P.src e x) (P.label e)

def update (f : X → Fin n → ℤ) (x : X) (i : Fin n) : ℤ :=
  fill P.C (rest (P.slots x))
    (P.residual x + P.total (P.view bit f) x - (bit x).toNat) i

theorem update_mono : Monotone (P.update bit) := by
  intro f g h x i
  apply fill_mono _ (le_trans zero_le_one P.pos)
  refine sub_le_sub (add_le_add le_rfl ?_) le_rfl
  refine sum_le_sum fun e _ => ?_
  unfold view readSlot
  split
  · exact h _ _
  · exact le_rfl

/-- The free slots start at the bottom of the finite interval. -/
def iterate : ℕ → X → Fin n → ℤ
  | 0 => fun _ _ => -P.C
  | t+1 => P.update bit (iterate t)

theorem iterate_bound (t : ℕ) (x : X) (i : Fin n) : |P.iterate bit t x i| ≤ P.C := by
  have : 0 ≤ P.C := le_trans zero_le_one P.pos
  cases t with
  | zero => simp [iterate,abs_of_nonneg this]
  | succ t => exact fill_bound this _ _ _

theorem iterate_mono : Monotone (P.iterate bit) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero => exact fun x i => (abs_le.mp (P.iterate_bound bit 1 x i)).1
  | succ t ih => exact P.update_mono bit ih

def limit (x : X) (i : Fin n) : ℤ :=
  sSup (Set.range fun t => P.iterate bit t x i)

/-- Each integer coordinate stabilizes, with no uniform time required. -/
theorem stable (x : X) (i : Fin n) :
    ∀ᶠ t in atTop, P.iterate bit t x i = P.limit bit x i := by
  have hb : BddAbove (Set.range fun t => P.iterate bit t x i) := by
    refine ⟨P.C, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (abs_le.mp (P.iterate_bound bit t x i)).2
  obtain ⟨t,ht⟩ := Int.csSup_mem (Set.range_nonempty _) hb
  filter_upwards [eventually_ge_atTop t] with u hu
  exact le_antisymm (le_csSup hb (Set.mem_range_self u)) (ht.ge.trans (P.iterate_mono bit hu x i))

/-- One update reads only finitely many stabilized values. -/
theorem fixed : P.update bit (P.limit bit) = P.limit bit := by
  funext x i
  have all : ∀ᶠ t in atTop, ∀ e ∈ P.incoming x,
      P.iterate bit t (P.src e x) (P.label e) = P.limit bit (P.src e x) (P.label e) :=
    (eventually_all_finset _).mpr fun _ _ => P.stable bit _ _
  obtain ⟨t,he,hi⟩ := (all.and ((tendsto_add_atTop_nat 1).eventually (P.stable bit x i))).exists
  have eq : P.total (P.view bit (P.iterate bit t)) x = P.total (P.view bit (P.limit bit)) x :=
    sum_congr rfl fun e h => by simp only [view,he e h]
  change P.update bit (P.iterate bit t) x i = _ at hi
  unfold update at hi ⊢
  rwa [eq] at hi

/-- The variable part of the completed row. -/
def solution := P.view bit (P.limit bit)

theorem solution_bound (x : X) (i : Fin n) : |P.solution bit x i| ≤ P.C := by
  obtain ⟨t,ht⟩ := (P.stable bit x i).exists
  have h := P.iterate_bound bit t x i
  have := P.pos
  unfold solution view readSlot
  rw [← ht]
  split_ifs
  · exact h
  · cases bit x <;> simp <;> omega
  · simp; omega

theorem solution_reserved (x : X) (hx : (P.slots x).Nonempty) :
    P.solution bit x ((P.slots x).min' hx) = (bit x).toNat :=
  reserved _ _ _ hx

theorem solution_off (x : X) (i : Fin n) (hi : i ∉ P.slots x) :
    P.solution bit x i = 0 := by
  have h : i ∉ rest (P.slots x) := by
    unfold rest
    split <;> simp [hi]
  simp [solution,view,readSlot,h,hi]

/-- At a fixed point the variable divergence equals the residual. -/
theorem balance (x : X) :
    (∑ i ∈ P.slots x, P.solution bit x i) - P.total (P.solution bit) x = P.residual x := by
  rcases (P.slots x).eq_empty_or_nonempty with he | he
  · obtain ⟨ha,hb⟩ := P.inactive x he
    simp [total,he,ha,hb]
  have hi : |P.total (P.solution bit) x| ≤ (P.incoming x).card * P.C := by
    unfold total
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s := P.incoming x)
      (f := fun e => |P.solution bit (P.src e x) (P.label e)|) (g := fun _ => P.C)
      fun _ _ => P.solution_bound bit _ _)
  let t := P.residual x + P.total (P.solution bit) x - (bit x).toNat
  have ht : |t| ≤ (rest (P.slots x)).card * P.C := by
    have := P.room x he
    have hb : (bit x).toNat ≤ 1 := by cases bit x <;> decide
    have h1 := abs_le.mp hi
    have h2 := le_abs_self (P.residual x)
    have h3 := neg_le_abs (P.residual x)
    unfold t
    rw [abs_le]
    omega
  have hf : ∑ i ∈ rest (P.slots x), P.limit bit x i = t := by
    rw [← P.fixed bit]
    exact fill_sum _ _ _ ht
  change (∑ i ∈ P.slots x, readSlot (P.slots x) (bit x).toNat i (P.limit bit x i)) - _ = _
  rw [readSlot_sum _ _ _ he, hf]
  unfold t
  omega

section Borel
variable [MeasurableSpace X] [Fintype E]

/-- Borel input data for the local rule. -/
structure BorelInput : Prop where
  slots : Measurable P.slots
  incoming : Measurable P.incoming
  src : ∀ e, Measurable (P.src e)
  residual : Measurable P.residual
  bits : Measurable bit

omit [Fintype E] in
theorem view_measurable (h : P.BorelInput bit) (f : X → Fin n → ℤ)
    (hf : ∀ i, Measurable fun x => f x i) (i : Fin n) :
    Measurable fun x => P.view bit f x i :=
  (measurable_of_countable fun p : Finset (Fin n) × Bool × ℤ =>
    readSlot p.1 p.2.1.toNat i p.2.2).comp (h.slots.prodMk (h.bits.prodMk (hf i)))

theorem total_measurable (h : P.BorelInput bit) (f : X → Fin n → ℤ)
    (hf : ∀ i, Measurable fun x => f x i) : Measurable (P.total f) :=
  (measurable_of_countable fun p : Finset E × (E → ℤ) => ∑ e ∈ p.1, p.2 e).comp
    (h.incoming.prodMk (Measurable.of_eval fun e => (hf (P.label e)).comp (h.src e)))

theorem iterate_measurable (h : P.BorelInput bit) (t : ℕ) :
    ∀ i, Measurable fun x => P.iterate bit t x i := by
  induction t with
  | zero => exact fun _ => measurable_const
  | succ t ih =>
    intro i
    have ht := P.total_measurable bit h _ (P.view_measurable bit h _ ih)
    let g : Finset (Fin n) × ℤ × ℤ × Bool → ℤ := fun p =>
      fill P.C (rest p.1) (p.2.1 + p.2.2.1 - p.2.2.2.toNat) i
    change Measurable (g ∘ fun x => (P.slots x,P.residual x,
      P.total (P.view bit (P.iterate bit t)) x,bit x))
    exact (measurable_of_countable g).comp
      (h.slots.prodMk (h.residual.prodMk (ht.prodMk h.bits)))

theorem solution_measurable (h : P.BorelInput bit) :
    Measurable (P.solution bit) := by
  refine Measurable.of_eval (P.view_measurable bit h _ fun i => ?_)
  refine measurable_of_tendsto_metrizable (fun t => P.iterate_measurable bit h t i) ?_
  exact tendsto_pi_nhds.mpr fun x => tendsto_nhds_of_eventually_eq (P.stable bit x i)

end Borel
end Problem
end Paper6.Flow
