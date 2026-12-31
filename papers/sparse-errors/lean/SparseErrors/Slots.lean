import SparseErrors.Distinct
import SparseErrors.Reverse

/-! # §§2–3. Apply the color experiment to vectors of independent priority slots -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Priority
open Experiment

variable {R : Finset G} {b J : ℕ}

omit [MeasurableSpace X] in
theorem key_site {x : X} (t : ↥(keys R x)) : ∃ g : ↥R, g.val • x = t.val.1 := by
  obtain ⟨⟨z,i⟩,m⟩ := t
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ((key_iff _ _ _ _).mp m))
  obtain ⟨a,e⟩ := Finset.mem_filter.mp hg
  exact ⟨⟨g,a⟩,e⟩

omit [MeasurableSpace X] in
theorem key_index {x : X} (t : ↥(keys R x)) : t.val.2 < R.card := by
  obtain ⟨⟨z,i⟩,m⟩ := t
  exact ((key_iff _ _ _ _).mp m).trans_le (Finset.card_filter_le ..)

def slots (d : Fin J) (v : X → Fin R.card → Fin J) (t : X × ℕ) :=
  if h : t.2 < R.card then v t.1 ⟨t.2,h⟩ else d

omit [Group G] [MulAction G X] in
theorem measurable_slots (d : Fin J) {v : X → Fin R.card → Fin J} (m : Measurable v) (i : ℕ) :
    Measurable fun x => (slots (R := R) d v (x,i)).val := by
  by_cases h : i < R.card
  · simp only [slots,dite_eq_left h]
    exact (measurable_of_countable (fun a : Fin J => a.val)).comp (m.eval (a := ⟨i,h⟩))
  simp only [slots,dite_eq_right h]
  exact measurable_const

omit [MeasurableSpace X] in
theorem independent_slots {u : X → Fin b}
    (uniq : ∀ x, ∀ a c : ↥R, u (a.val • x) = u (c.val • x) → a.val • x = c.val • x)
    (d : Fin J) (x : X) (F : (↥(keys R x) → Fin J) → Prop) :
    mean (fun w : Fin b → Fin R.card → Fin J =>
      bit (F (fun t => slots (R := R) d (w ∘ u) t.val))) =
    mean (fun l => bit (F l)) := by
  let : Nonempty (Fin J) := ⟨d⟩
  let i (t : ↥(keys R x)) : Fin b × Fin R.card := (u t.val.1,⟨_,key_index t⟩)
  have inj : Function.Injective i := by
    intro a c e
    refine Subtype.ext (Prod.ext ?_ (congrArg (fun t => t.2.val) e))
    obtain ⟨g,hg⟩ := key_site a
    obtain ⟨k,hk⟩ := key_site c
    have h : u a.val.1 = u c.val.1 := congrArg Prod.fst e
    rw [← hg,← hk] at h ⊢
    exact uniq _ g k h
  let f := fun w : Fin b → Fin R.card → Fin J =>
    bit (F (fun t => slots (R := R) d (w ∘ u) t.val))
  rw [← mean_equiv (Equiv.curry (Fin b) (Fin R.card) (Fin J)) f]
  refine Eq.trans ?_ (Experiment.restrict i inj (fun l => bit (F l)))
  apply congrArg mean
  funext w
  apply congrArg bit
  apply congrArg F
  funext t
  exact dite_eq_left (key_index t)

theorem prob_bound {I : Type} [Fintype I] [Nonempty I] (F : I → Prop) {h : ℕ}
    (pos : 0 < h) (e : h * (Finset.univ.filter F).card ≤ Fintype.card I) :
    mean (fun l => bit (F l)) ≤ 1 / h := by
  rw [mean_bit,div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr pos),
    mul_comm,one_mul,← Nat.cast_mul,Nat.cast_le]
  exact e

end Priority
end SparseErrors
