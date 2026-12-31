import PadicSeparation.Lower

/-! # §5. The precise separation threshold for Laurent arrays -/

noncomputable section
open scoped Classical
namespace PadicSeparation
variable {p r : ℕ} [hp : Fact p.Prime]

abbrev Lamps (r : ℕ) := Box (2*r) r

/-- The exponents are i-r, with i from 0 to 2r. -/
def translation (u : ℤ_[p]ˣ) (a : Lamps r) :=
  value u.val (raw a) * ((u⁻¹).val)^r

def Separates (u : ℤ_[p]ˣ) (r s : ℕ) :=
  Function.Injective fun a : Lamps r => PadicInt.toZModPow s (translation u a)

def precision (u : ℤ_[p]ˣ) (r : ℕ) : ℕ∞ :=
  if h : ∃ s, Separates u r s then (Nat.find h : ℕ∞) else ⊤

theorem difference (c : Coeff (2*r)) (h : bounded (2*r) c) :
    ∃ a b : Lamps r, raw a - raw b = c := by
  let a : Lamps r := fun i => ⟨max (c i - r) (-(r:ℤ)),by
    have := h i
    rw [Set.mem_Icc]
    omega⟩
  let b : Lamps r := fun i => ⟨(a i).val - c i,by
    have := h i
    simp only [a,Set.mem_Icc]
    omega⟩
  exact ⟨a,b,by funext i; simp [b,raw]⟩

theorem equal_iff (u : ℤ_[p]ˣ) (a b : Lamps r) (s : ℕ) :
    PadicInt.toZModPow s (translation u a) = PadicInt.toZModPow s (translation u b) ↔
      PadicInt.toZModPow s (value u.val (raw a - raw b)) = 0 := by
  rw [value_sub,map_sub,sub_eq_zero]
  simp only [translation,map_mul]
  exact (((u⁻¹).isUnit.pow r).map (PadicInt.toZModPow s)).mul_left_inj

theorem separates_iff (u : ℤ_[p]ˣ) (hr : 1 ≤ r) (s : ℕ) :
    Separates u r s ↔ maxVal (2*r) (2*r) u.val < s := by
  rw [maxVal_lt (by omega)]
  constructor
  · intro sep c ne bd he
    obtain ⟨a,b,rfl⟩ := difference c bd
    exact ne (sub_eq_zero.mpr (congrArg raw (sep ((equal_iff u a b s).mpr he))))
  · intro h a b e
    have bd : bounded (2*r) (raw a - raw b) := by
      intro i
      have ha := raw_bounded a i
      have hb := raw_bounded b i
      rw [Pi.sub_apply]
      omega
    have rEq : raw a = raw b := sub_eq_zero.mp (by
      by_contra ne
      exact h _ ne bd ((equal_iff u a b s).mp e))
    exact funext fun i => Subtype.ext (congrFun rEq i)

theorem le_precision (u : ℤ_[p]ˣ) (hr : 1 ≤ r) (k : ℕ) :
    (k : ℕ∞) < precision u r ↔ ¬ Separates u r k := by
  unfold precision
  split
  next e =>
    rw [ENat.natCast_lt_natCast]
    constructor
    · exact fun h g => (Nat.find_min' e g).not_gt h
    intro h
    by_contra! a
    exact h ((separates_iff u hr _).mpr
      (lt_of_lt_of_le ((separates_iff u hr _).mp (Nat.find_spec e)) (ENat.natCast_le_natCast.mpr a)))
  next e => exact iff_of_true (by simp) (fun h => e ⟨_,h⟩)

/-- Equation (16), including the possibility of an infinite maximum. -/
theorem precision_eq (u : ℤ_[p]ˣ) (hr : 1 ≤ r) :
    precision u r = V 1 (2*r) u.val + 1 := by
  have e : V 1 (2*r) u.val = maxVal (2*r) (2*r) u.val := by
    simp only [V,Real.rpow_one,Nat.floor_natCast]
  rw [e]
  apply ENat.eq_of_forall_natCast_le_iff
  rintro (_|k)
  · simp
  rw [Nat.cast_succ,ENat.add_one_le_iff (by simp),le_precision u hr,separates_iff u hr,not_lt]
  cases h : maxVal (2*r) (2*r) u.val using ENat.recTopCoe with
  | top => simp
  | coe n => simp only [← Nat.cast_succ,ENat.natCast_le_natCast,Nat.succ_le_succ_iff]

theorem separation_count (u : ℤ_[p]ˣ) {s : ℕ} (h : Separates u r s) :
    (2*r+1 : ℝ) * Real.logb p (2*r+1) ≤ s := by
  have bound := Fintype.card_le_of_injective _ h
  rw [card_box,ZMod.card] at bound
  have a := (count_iff (N := 2*r) (B := 2*r) (k := s) hp.out.one_lt).not.mp
    (not_lt.mpr bound)
  push_cast at a
  exact le_of_not_gt a

/-- The finite part of Corollary 6 in its stated precision convention. -/
theorem corollary6_finite (u : ℤ_[p]ˣ) (hr : 1 ≤ r) :
    (∀ s : ℕ, precision u r = s → (2*r+1 : ℝ) * Real.logb p (2*r+1) ≤ s) ∧
    precision u r = V 1 (2*r) u.val + 1 := by
  refine ⟨fun s e => separation_count u (r := r) ?_,precision_eq u hr⟩
  by_contra nope
  exact (lt_irrefl (s : ℕ∞)) (e ▸ (le_precision u hr s).mpr nope)
end PadicSeparation
