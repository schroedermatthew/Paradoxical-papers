import Paper8.ExampleCircle
import Paper8.RankExampleLine

/-! §10.4. Dyadic solenoid, the real one-parameter subgroup, and the
description of neighborhoods by a single finite-depth coordinate. -/

open Finset Set Paper8.Dyadic
noncomputable section
namespace Paper8.Solenoid

def groupS : AddSubgroup (ℕ → UnitAddCircle) where
  carrier := {f | ∀ n, f (n+1) + f (n+1) = f n}
  zero_mem' := fun _ => zero_add _
  add_mem' := by
    intro f g hf hg n
    change f (n+1) + g (n+1) + (f (n+1) + g (n+1)) = f n + g n
    rw [add_add_add_comm,hf n,hg n]
  neg_mem' := by
    intro f hf n
    change -f (n+1) + -f (n+1) = -f n
    rw [← neg_add,hf n]

abbrev S := ↥groupS

theorem closed : IsClosed (groupS : Set (ℕ → UnitAddCircle)) := by
  change IsClosed {f : ℕ → UnitAddCircle | ∀ n, f (n+1) + f (n+1) = f n}
  simp only [← Set.iInter_ofPred]
  exact isClosed_iInter fun n => isClosed_eq ((continuous_apply _).add (continuous_apply _))
    (continuous_apply _)

instance : CompactSpace S := isCompact_iff_compactSpace.mp closed.isCompact

def coord (n : ℕ) : S →+ UnitAddCircle where
  toFun z := z.val n
  map_add' _ _ := rfl
  map_zero' := rfl

theorem coord_continuous (n : ℕ) : Continuous (coord n) :=
  (continuous_apply n).comp continuous_subtypeVal

def curve : ℝ →+ S where
  toFun x := ⟨fun n => ((x/2^n : ℝ) : UnitAddCircle),by
    intro n
    rw [← AddCircle.coe_add,pow_succ]
    congr 1
    ring⟩
  map_zero' := Subtype.ext (funext fun n => by
    change ((↑((0:ℝ)/2^n)) : UnitAddCircle) = 0
    simp)
  map_add' x y := Subtype.ext (funext fun n => by
    change (↑((x+y)/2^n) : UnitAddCircle) = ↑(x/2^n) + ↑(y/2^n)
    rw [add_div,AddCircle.coe_add])

theorem curve_continuous : Continuous curve := by
  apply Continuous.subtype_mk
  exact continuous_pi fun _ => by fun_prop

theorem curve_injective : Function.Injective curve := by
  apply (injective_iff_map_eq_zero curve).mpr
  intro x hx
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near (le_max_left (1 : ℝ) |x|) (by norm_num : (1:ℝ)<2)
  let k := n+1
  have h : (↑(x/2^k) : UnitAddCircle) = 0 := congrArg (coord k) hx
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul,mul_one] at hz
  have lt : |(z:ℝ)| < 1 := by
    rw [hz,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),div_lt_one (by positivity)]
    exact (le_max_right _ _).trans_lt hn
  have hlt : |z| < 1 := by exact_mod_cast lt
  have e : z = 0 := by rw [abs_lt] at hlt; omega
  rw [e,Int.cast_zero,eq_comm,div_eq_zero_iff] at hz
  exact hz.resolve_right (by positivity)

theorem project {j k : ℕ} (h : j ≤ k) (x : S) :
    (2^(k-j) : ℕ) • coord k x = coord j x := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    rw [show k+1-j = k-j+1 by omega,pow_succ,mul_smul,two_smul]
    rw [show coord (k+1) x + coord (k+1) x = coord k x from x.property k,ih]

end Paper8.Solenoid
