import LampDimension.Actions
import LampSpeed.PhaseBernoulli

/-! # §6.2. The free Bernoulli action, and its periodic Borel sets -/

open Set MeasureTheory Filter LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampDimension.Bernoulli

abbrev W := Lamp 1
abbrev Bits := W → Bool
def free : Set Bits := {x | ∀ g, shift g x = x → g = 1}

theorem borel : MeasurableSet free := by
  apply Measurable.setOf
  exact Measurable.forall fun g =>
    ((shift_preserves g).measurable.eq measurable_id).imp measurable_const

theorem full : ∀ᵐ x ∂coins W, x ∈ free := by
  apply ae_all_iff.mpr
  intro g
  by_cases h : g = 1
  · exact Eventually.of_forall fun _ _ => h
  exact (measure_eq_zero_iff_ae_notMem.mp (fixed_null g h)).mono fun _ e h => (e h).elim

theorem invariant (g : W) {x : Bits} (h : x ∈ free) : shift g x ∈ free := by
  intro a e
  have c : g⁻¹ * a * g = 1 := h _ (by
    rw [shift_mul,shift_mul,e,← shift_mul,inv_mul_cancel,shift_one])
  have d := congrArg (fun z => g * z * g⁻¹) c
  simpa [← mul_assoc] using d

def act (g : W) (x : free) : free := ⟨shift g x.val,invariant g x.property⟩

theorem act_measurable (g : W) : Measurable (act g) :=
  ((shift_preserves g).measurable.comp measurable_subtypeVal).subtype_mk

theorem act_free (x : free) (g : W) (h : act g x = x) : g = 1 :=
  x.property g (congrArg Subtype.val h)

def T (k : ℤ) : W := ⟨0,k⟩
def t (k : ℤ) := act (T k)

theorem t_zero (x : free) : t 0 x = x := Subtype.ext (shift_one _)

theorem T_add (k l : ℤ) : T (k+l) = T k * T l := by
  apply Lamp.ext <;> simp [mul_lamps,T]

theorem t_add (k l : ℤ) (x : free) : t (k+l) x = t k (t l x) := by
  unfold t
  rw [T_add]
  exact Subtype.ext (shift_mul _ _ _)

/-- The invariant indicator has an almost surely constant value along
every integer shift simultaneously. -/
theorem period_constant {A : Set free} (m : MeasurableSet A) {P : ℕ} (p : 0 < P)
    (period : ∀ x, t P x ∈ A ↔ x ∈ A) :
    ∃ x : free, (∀ n : ℤ, t n x ∈ A) ∨ ∀ n : ℤ, t n x ∉ A := by
  let B := Subtype.val '' A
  have bm : MeasurableSet B := borel.subtype_image m
  have mem (x : free) : x.val ∈ B ↔ x ∈ A :=
    ⟨fun ⟨a,ha,e⟩ => Subtype.ext e ▸ ha,fun e => ⟨x,e,rfl⟩⟩
  have all (x : free) (n : ℕ) : t ((P:ℤ)*n) x ∈ A ↔ x ∈ A := by
    induction n with
    | zero => simp [t_zero]
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,add_comm,t_add,period,ih]
  have hinf : {g | shift g ⁻¹' B = B}.Infinite := by
    have inj : Function.Injective (fun n : ℕ => T ((P:ℤ)*n)) := by
      intro i j e
      have a : (P:ℤ)*i = (P:ℤ)*j := congrArg Lamp.height e
      exact_mod_cast mul_left_cancel₀ (show (P:ℤ) ≠ 0 by omega) a
    refine (infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    ext x
    by_cases h : x ∈ free
    · let y : free := ⟨x,h⟩
      change (t ((P:ℤ)*n) y).val ∈ B ↔ y.val ∈ B
      rw [mem,mem,all]
    · constructor
      · rintro ⟨a,_,e⟩
        have ha := a.property
        rw [e] at ha
        have b := invariant (T ((P:ℤ)*n))⁻¹ ha
        rw [← shift_mul, inv_mul_cancel, shift_one] at b
        exact (h b).elim
      · rintro ⟨a,_,rfl⟩
        exact (h a.property).elim
  rcases zero_one bm hinf with zero | one
  · have h : ∀ᵐ x ∂coins W, ∀ k : ℤ, shift (T k) x ∉ B := ae_all_iff.mpr
      fun k => measure_eq_zero_iff_ae_notMem.mp
        (((shift_preserves (T k)).measure_preimage bm.nullMeasurableSet).trans zero)
    obtain ⟨x,hx,hn⟩ := (full.and h).exists
    exact ⟨⟨x,hx⟩,.inr fun k e => hn k ((mem _).mpr e)⟩
  · have h : ∀ᵐ x ∂coins W, ∀ k : ℤ, shift (T k) x ∉ Bᶜ := ae_all_iff.mpr
      fun k => measure_eq_zero_iff_ae_notMem.mp
        (((shift_preserves (T k)).measure_preimage bm.compl.nullMeasurableSet).trans one)
    obtain ⟨x,hx,hn⟩ := (full.and h).exists
    exact ⟨⟨x,hx⟩,.inl fun k => (mem _).mp (not_not.mp (hn k))⟩

end LampDimension.Bernoulli
