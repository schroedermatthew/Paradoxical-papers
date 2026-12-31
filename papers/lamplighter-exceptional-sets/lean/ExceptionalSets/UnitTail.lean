import ExceptionalSets.Box

/-! # §5. Tails of digits and the last residue at finite precision -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets.UnitShift
variable {p : ℕ} [hp : Fact p.Prime]
local instance : MeasurableSpace ℤ_[p] := borel _
local instance : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- The low n digits as a natural number. -/
def low (n : ℕ) (x : ℤ_[p]) : ℕ := (PadicInt.toZModPow n x).val

def tail (n : ℕ) (x : ℤ_[p]) := x - low n x

theorem low_lt (n : ℕ) (x : ℤ_[p]) : low n x < p^n := ZMod.val_lt _

theorem low_mem (n : ℕ) (x : ℤ_[p]) : (low n x : ℤ_[p]) ∈ ball n x := by
  change PadicInt.toZModPow n (low n x) = _
  rw [map_natCast,low,ZMod.natCast_zmod_val]

theorem low_nat (n a : ℕ) : low n (a : ℤ_[p]) = a % p^n := by
  rw [low,map_natCast,ZMod.val_natCast]

theorem low_mod {n m : ℕ} (nm : n ≤ m) (x : ℤ_[p]) :
    low m x % p^n = low n x := by
  rw [← low_nat (p := p)]
  exact congrArg ZMod.val (coarser nm (low_mem m x))

theorem tail_coarser {n m : ℕ} (nm : n ≤ m) {x y : ℤ_[p]} (eq : tail n x = tail n y) :
    tail m x = tail m y := by
  let r := low m x / p^n
  have np := pow_pos hp.out.pos n
  have lt : r < p^(m-n) := by
    rw [show r = low m x / p^n from rfl,Nat.div_lt_iff_lt_mul np,
      ← pow_add,Nat.sub_add_cancel nm]
    exact low_lt _ _
  have eqx : low m x = low n x + p^n*r := by
    rw [← low_mod nm x]
    exact (Nat.mod_add_div _ _).symm
  have lty : low n y + p^n*r < p^m := calc
    _ < p^n + p^n*r := Nat.add_lt_add_right (low_lt n y) _
    _ = p^n*(r+1) := by rw [Nat.mul_add,Nat.mul_one,add_comm]
    _ ≤ p^n*p^(m-n) := Nat.mul_le_mul_left _ lt
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le nm]
  have diff : y = (low n y + p^n*r : ℕ) + (x - (low m x : ℤ_[p])) := by
    rw [eqx,Nat.cast_add,Nat.cast_add]
    unfold tail at eq
    linear_combination -eq
  have eqy : low m y = low n y + p^n*r := by
    rw [← Nat.mod_eq_of_lt lty,← low_nat (p := p)]
    apply congrArg ZMod.val
    have hx : PadicInt.toZModPow m (low m x) = PadicInt.toZModPow m x := low_mem m x
    exact (congrArg (PadicInt.toZModPow m) diff).trans (by rw [map_add,map_sub,hx,sub_self,add_zero])
  rw [tail,tail,eqy]
  exact (sub_eq_iff_eq_add'.mpr diff).symm

theorem tail_step (n : ℕ) (x : ℤ_[p]) :
    tail n x = tail n (x+1) ↔ x ∉ ball n (-1) := by
  constructor
  · intro eq mem
    have m : PadicInt.toZModPow n x = -1 := by
      change PadicInt.toZModPow n x = PadicInt.toZModPow n (-1) at mem
      simpa using mem
    have z : low n (x+1) = 0 := by rw [low,map_add,map_one,m,neg_add_cancel,ZMod.val_zero]
    rw [tail,tail,z,Nat.cast_zero,sub_zero,sub_eq_iff_eq_add,add_assoc] at eq
    have e : (0:ℤ_[p]) = 1 + low n x := add_left_cancel ((add_zero x).trans eq)
    have k : (0:ℕ) = 1 + low n x := by exact_mod_cast e
    omega
  · intro nx
    have lt : low n x + 1 < p^n := by
      have h := low_lt n x
      by_contra! bad
      have e : low n x + 1 = p^n := by omega
      apply nx
      change PadicInt.toZModPow n x = PadicInt.toZModPow n (-1)
      rw [map_neg,map_one,eq_neg_iff_add_eq_zero]
      have k := congrArg (Nat.cast : ℕ → ZMod (p^n)) e
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at k
      simpa only [low,ZMod.natCast_zmod_val] using k
    have e : low n (x+1) = low n x + 1 := by
      rw [← Nat.mod_eq_of_lt lt,← low_nat (p := p)]
      apply congrArg ZMod.val
      rw [map_add,map_natCast,Nat.cast_add,Nat.cast_one,map_one]
      simp only [low,ZMod.natCast_zmod_val]
    rw [tail,tail,e,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]

theorem tail_measurable (n : ℕ) : Measurable (tail (p := p) n) := by
  have m : Measurable (PadicInt.toZModPow (p := p) n) := by
    exact measurable_to_countable fun y => (ball_open n y).measurableSet
  exact measurable_id.sub ((measurable_of_countable (fun i : ZMod (p^n) => (i.val : ℤ_[p]))).comp m)

end ExceptionalSets.UnitShift
