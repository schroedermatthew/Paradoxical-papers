import LampSpeed.Lower
import Mathlib.Dynamics.Ergodic.Action.Basic

/-! §1. Rank zero admits a swap of the two integer coordinates. The lamp
is the literal quotient of the integer Laurent ring by T 1 - 1. -/

open LaurentPolynomial LampSpeed.Strip LampSpeed.Wreath MeasureTheory
noncomputable section
namespace LampSpeed.RankZero

abbrev Q : R := T 1 - 1
abbrev I : Ideal R := Ideal.span ({Q} : Set R)
abbrev Lamp := R ⧸ I

theorem Q_ne : Q ≠ 0 := by
  intro h
  have e := congrArg (fun p : R => p.coeff 1) (sub_eq_zero.mp h)
  simp only [← T_zero, T_apply, ite_true, one_ne_zero, ite_false] at e

theorem rank_zero : rank Lamp = 0 := rank_cyclic Q Q_ne

/-- In the quotient every Laurent monomial becomes 1, including all
negative powers. -/
theorem shift_eq_one (n : ℤ) : Ideal.Quotient.mk I (T n) = 1 := by
  have h1 : Ideal.Quotient.mk I (T 1) = 1 := by
    have h : Ideal.Quotient.mk I Q = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q)
    rwa [Q, map_sub, map_one, sub_eq_zero] at h
  induction n using Int.induction_on with
  | zero => rw [T_zero, map_one]
  | succ i ih => rw [T_add, map_mul, ih, h1, mul_one]
  | pred i ih =>
    rw [show -(i:ℤ) = -(i:ℤ) - 1 + 1 by omega, T_add, map_mul, h1, mul_one] at ih
    exact ih

theorem shift_trivial (h : ℤ) (x : Lamp) : (T h : R) • x = x := by
  refine (Algebra.smul_def (T h : R) x).trans ?_
  rw [Ideal.Quotient.algebraMap_eq, shift_eq_one, one_mul]

def evaluate : Lamp →+* ℤ :=
  Ideal.Quotient.lift I (eval₂ (RingHom.id ℤ) 1) (by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp only [Q, map_mul, map_sub, map_one, eval₂_T, one_zpow, Units.val_one,
      sub_self, zero_mul])

theorem cast_evaluate (x : Lamp) : (evaluate x : Lamp) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Int.cast_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, shift_eq_one, mul_one,
      show LaurentPolynomial.C a = (a : R) by simp, map_intCast, map_intCast, Int.cast_id]

/-- Evaluation at 1 and the integer constant polynomials are inverse. -/
def asInt : Lamp ≃+* ℤ where
  toFun := evaluate
  invFun z := z
  left_inv := cast_evaluate
  right_inv z := (map_intCast evaluate z).trans Int.cast_id
  map_add' := map_add evaluate
  map_mul' := map_mul evaluate

instance : Countable Lamp := asInt.injective.countable

def gen : Fin 1 → Lamp := fun _ => 1

theorem generates : Submodule.span R (Set.range gen) = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : (1 : Lamp) ∈ Submodule.span R (Set.range gen) :=
    Submodule.subset_span ⟨0,rfl⟩
  have he : p • (1 : Lamp) = Ideal.Quotient.mk I p := by
    refine (Algebra.smul_def p (1 : Lamp)).trans ?_
    rw [Ideal.Quotient.algebraMap_eq, mul_one]
  rw [← he]
  exact Submodule.smul_mem _ _ h

/-- The coordinate swap is an automorphism because all shifts act
trivially on the lamp. -/
def swap : Wreath Lamp ≃* Wreath Lamp where
  toFun g := ⟨asInt.symm g.ht, asInt g.lamp⟩
  invFun g := ⟨asInt.symm g.ht, asInt g.lamp⟩
  left_inv g := Wreath.ext (asInt.symm_apply_apply _) (asInt.apply_symm_apply _)
  right_inv g := Wreath.ext (asInt.symm_apply_apply _) (asInt.apply_symm_apply _)
  map_mul' g h := by
    refine Wreath.ext ?_ ?_
    · change asInt.symm (g.ht+h.ht) = asInt.symm g.ht + (T (asInt g.lamp) : R) • asInt.symm h.ht
      rw [shift_trivial, map_add]
    · change asInt (g.lamp + (T g.ht : R) • h.lamp) = asInt g.lamp + asInt h.lamp
      rw [shift_trivial, map_add]

/-- A fixed point is enough for the pointwise multiplicity assumption.
The kernel counts group elements, and swap is injective. -/
abbrev law : Measure Unit := Measure.dirac ()

theorem kernel (x : Unit) :
    {g : Wreath Lamp | swap g = 1 ∧ (fun _ : Unit => 0 : Unit → ℕ) (g • x) = 0} = {1} := by
  ext g
  exact ⟨fun h => swap.map_eq_one_iff.mp h.1, fun h => ⟨swap.map_eq_one_iff.mpr h, rfl⟩⟩

theorem preserves (g : Wreath Lamp) :
    MeasurePreserving (fun x : Unit => g • x) law law := by
  have h : (fun x : Unit => g • x) = id := funext fun _ => Subsingleton.elim _ _
  rw [h]
  exact MeasurePreserving.id law

def transport : Transport (Wreath Lamp) Lamp law where
  pmp := preserves
  erg s _ _ := by
    by_cases h : () ∈ s
    · right
      have h' : s = Set.univ := Set.eq_univ_of_forall (by rintro ⟨⟩; exact h)
      simp [h']
    · left
      have h' : s = ∅ := Set.eq_empty_of_forall_notMem (by rintro ⟨⟩; exact h)
      simp [h']
  C g _ := swap g
  meas _ := measurable_const
  law g h _ := map_mul swap g h
  label _ := 0
  ml := measurable_const
  finite := .of_forall fun x => by rw [kernel x]; exact Set.finite_singleton _

theorem ergodic : ErgodicSMul (Wreath Lamp) Unit law := by
  let : SMulInvariantMeasure (Wreath Lamp) Unit law :=
    ⟨fun g _ hs => (preserves g).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨?_⟩
  intro s hs hi
  apply Filter.eventuallyEmptyOrUniv_iff.mpr
  rcases transport.erg s hs hi with h|h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h)
  · exact Or.inl (ae_iff.mpr h)

theorem measurable_transport : Measurable (Function.uncurry transport.C) :=
  measurable_from_prod_countable_right transport.meas

theorem moment (w : NormData Lamp) : transport.Moment w :=
  fun g => integrable_const (w.len (swap g) : ℝ)

theorem mean (g : Wreath Lamp) : transport.mean g = (asInt g.lamp : ℝ) := by
  change (∫ _ : Unit, (asInt g.lamp : ℝ) ∂law) = _
  simp [integral_const]

theorem mean_lamp : transport.mean (put 1) = 1 := by
  rw [mean]
  simp [put]

theorem mean_shift : transport.mean tau = 0 := by
  rw [mean]
  simp [tau, up]

/-- The moment and multiplicity assumptions of Theorem A hold, but the
mean height does not factor through source height. -/
theorem counterexample :
    rank Lamp = 0 ∧ Submodule.span R (Set.range gen) = ⊤ ∧
    transport.Moment (wordNorm gen generates) ∧
    (∀ x, {g | transport.C g x = 1 ∧ transport.label (g • x) = transport.label x} = {1}) ∧
    transport.mean (put 1) = 1 ∧ transport.mean tau = 0 ∧
    ¬(∀ g, transport.mean g = transport.mean tau * g.ht) := by
  refine ⟨rank_zero, generates, moment _, kernel, mean_lamp, mean_shift, ?_⟩
  intro h
  have he := h (put 1)
  rw [mean_lamp, mean_shift, zero_mul] at he
  exact one_ne_zero he

end LampSpeed.RankZero
