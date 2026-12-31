import LampSpeed.PhaseGroup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-! §5, Theorem B. The orbit of zero under the phase translation,
the integer carry, and the cocycle identities. -/

open MeasureTheory Set
noncomputable section
namespace LampSpeed.Phase

abbrev Orbit (k b : ℕ) := {p : ZMod b // ∃ n : ℤ, p = (k : ZMod b) * n}

variable {k b : ℕ}

def base (k b : ℕ) : Orbit k b := ⟨0, 0, by simp⟩

instance : Nonempty (Orbit k b) := ⟨base k b⟩

def rot (g : Lamp k) (p : Orbit k b) : Orbit k b :=
  ⟨p.val - (k : ZMod b)*g.height, by
    obtain ⟨n, hn⟩ := p.property
    exact ⟨n - g.height, by rw [hn, Int.cast_sub, mul_sub]⟩⟩

@[simp] theorem rot_one (p : Orbit k b) : rot 1 p = p := by
  ext
  simp [rot]

theorem rot_mul (g h : Lamp k) (p : Orbit k b) : rot (g*h) p = rot g (rot h p) := by
  apply Subtype.ext
  simp only [rot, mul_height, Int.cast_add]
  ring

theorem rot_transitive (p q : Orbit k b) : ∃ g : Lamp k, rot g p = q := by
  obtain ⟨i, hi⟩ := p.property
  obtain ⟨j, hj⟩ := q.property
  refine ⟨⟨0, i-j⟩, Subtype.ext ?_⟩
  simp only [rot, hi, hj, Int.cast_sub]
  ring

theorem rot_tau_pow (p : Orbit k b) (n : ℕ) : rot (tau k ^ (b*n)) p = p := by
  apply Subtype.ext
  simp [rot, pow_height, tau]

variable [NeZero b]

def label (p : Orbit k b) : ℕ := p.val.val

theorem label_lt (p : Orbit k b) : label p < b := ZMod.val_lt _

theorem label_injective : Function.Injective (label : Orbit k b → ℕ) := by
  intro p q e
  exact Subtype.ext (ZMod.val_injective _ e)

/-- The signed change of the flattened origin, divided by b. -/
def carry (g : Lamp k) (p : Orbit k b) : ℤ :=
  ((k:ℤ) * g.height + label (rot g p) - label p) / b

theorem carry_mul (g : Lamp k) (p : Orbit k b) :
    (b:ℤ) * carry g p = k * g.height + label (rot g p) - label p := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [label, rot]

theorem carry_add (g h : Lamp k) (p : Orbit k b) :
    carry (g*h) p = carry g (rot h p) + carry h p := by
  apply mul_left_cancel₀ (show (b:ℤ) ≠ 0 by exact_mod_cast NeZero.ne b)
  rw [carry_mul, mul_add, carry_mul, carry_mul, rot_mul, mul_height]
  ring

def code (g : Lamp k) (p : Orbit k b) : Lamp b :=
  ⟨translate (label (rot g p)) g.lamps, carry g p⟩

theorem code_mul (g h : Lamp k) (p : Orbit k b) :
    code (g*h) p = code g (rot h p) * code h p := by
  refine Lamp.ext ?_ (carry_add g h p)
  rw [mul_lamps]
  simp only [code, mul_lamps, rot_mul, map_add, translate_translate, carry_mul]
  rw [show (k:ℤ)*g.height + label (rot g (rot h p)) - label (rot h p) +
      label (rot h p) = label (rot g (rot h p)) + k*g.height by ring]

theorem kernel_test (g : Lamp k) (p : Orbit k b) (he : code g p = 1) :
    g.lamps = 0 ∧ (label p : ℤ) - k*g.height = label (rot g p) := by
  constructor
  · apply (translate (label (rot g p) : ℤ)).injective
    rw [map_zero]
    exact congrArg Lamp.lamps he
  · have h : carry g p = 0 := congrArg Lamp.height he
    have e := carry_mul g p
    rw [h, mul_zero] at e
    linarith

theorem label_kernel [NeZero k] (g : Lamp k) (p : Orbit k b) :
    code g p = 1 ∧ label (rot g p) = label p ↔ g = 1 := by
  constructor
  · rintro ⟨he, hp⟩
    obtain ⟨h1,h2⟩ := kernel_test g p he
    rw [hp] at h2
    have hz : (k:ℤ) * g.height = 0 := by linarith
    exact Lamp.ext h1 ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast NeZero.ne k))
  · rintro rfl
    simp [code, carry]
    rfl

/-- With a constant endpoint label there are still at most ceil (b/k) moves. -/
theorem constant_label_kernel [NeZero k] (p : Orbit k b) :
    {g : Lamp k | code g p = 1}.Finite ∧
      {g : Lamp k | code g p = 1}.ncard ≤ ⌈(b : ℝ)/k⌉₊ := by
  let m := ⌈(b : ℝ)/k⌉₊
  let r := (label p : ℤ)/k
  have hk : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hr : (0 : ℝ) < k := by exact_mod_cast hk
  have hbound : (b : ℤ) ≤ m*k := by
    have h : (b : ℝ) ≤ m*k := (div_le_iff₀ hr).mp (Nat.le_ceil _)
    exact_mod_cast h
  let f := @Lamp.height k
  let I := Ioc (r-m) r
  have hm : MapsTo f {g : Lamp k | code g p = 1} I := by
    intro g hg
    have h := (kernel_test g p hg).2
    have h' : (label (rot g p) : ℤ) < b := by exact_mod_cast label_lt (rot g p)
    change r - m < g.height ∧ g.height ≤ r
    constructor
    · rw [sub_lt_iff_lt_add]
      unfold r
      rw [Int.ediv_lt_iff_lt_mul hk]
      nlinarith
    · change g.height ≤ (label p : ℤ)/k
      rw [Int.le_ediv_iff_mul_le hk]
      nlinarith
  have hi : InjOn f {g : Lamp k | code g p = 1} :=
    fun g hg z hz e => Lamp.ext ((kernel_test g p hg).1.trans (kernel_test z p hz).1.symm) e
  have hf : I.Finite := finite_Ioc _ _
  refine ⟨Set.Finite.of_injOn hm hi hf, (Set.ncard_le_ncard_of_injOn f hm hi hf).trans ?_⟩
  change (Ioc (r - m) r).ncard ≤ m
  rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc, sub_sub_cancel]
  simp

/-- A unit shift can have identity output although the phase changes. -/
theorem zero_height_example : code (tau 1) (⟨1, 1, by norm_num⟩ : Orbit 1 2) = 1 ∧
    label (rot (tau 1) (⟨1, 1, by norm_num⟩ : Orbit 1 2)) ≠ 1 := by
  constructor
  · apply Lamp.ext
    · simp [code, tau]
    · decide
  · norm_num [label, rot, tau]

lemma rank_two_one (p : Orbit 2 1) : carry (tau 2) p = 2 := by
  have e : label p = 0 := by have := label_lt p; omega
  have e' : label (rot (tau 2) p) = 0 := by have := label_lt (rot (tau 2) p); omega
  rw [carry, e, e']
  norm_num [tau]

end LampSpeed.Phase
