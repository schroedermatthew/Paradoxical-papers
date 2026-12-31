import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.Positivity
import Paper7.Lists
import Paper7.ProbabilityInvariant

/-!
# Paper 7, §10.3. The dyadic odometer

Cut at the residues 2^k modulo 2^(k+1). The endpoints are disjoint,
yet the position of zero in these lists increases without bound.
-/

noncomputable section
open Classical Set Function MeasureTheory Filter
open scoped Padic
namespace Paper7.Ordering.Dyadic

abbrev X := ℤ_[2]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

def blockIndex (k : ℕ) := 2^(k+1)-2

theorem block_size (k) : blockIndex k + 2 = 2^(k+1) := by
  have h := Nat.lt_two_pow_self (n := k+1)
  unfold blockIndex
  omega

theorem fiber (k : ℕ) (a : ZMod (2^k)) :
    MeasurableSet {x : X | PadicInt.toZModPow k x = a} := by
  have h : {x : X | PadicInt.toZModPow k x = a} =
      {x : X | ‖x - (a.val : X)‖ ≤ (2 : ℝ) ^ (-(k : ℤ))} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),
      PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero]
  rw [h]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

def shifted (k : ℕ) (x : X) := x + ((2^k : ℕ) : X) - 1
def residue (k) (x : X) := PadicInt.toZModPow (k+1) (shifted k x)
def pos (k) (x : X) := (residue k x).val

theorem pos_borel (k) : Measurable (pos k) := by
  have hm : Measurable (shifted k) := by unfold shifted; fun_prop
  apply measurable_to_countable'
  intro n
  by_cases hn : n < 2^(k+1)
  · have e : pos k ⁻¹' {n} = shifted k ⁻¹'
        {x : X | PadicInt.toZModPow (k+1) x = (n : ZMod (2^(k+1)))} := by
      ext x
      change (residue k x).val = n ↔ residue k x = (n : ZMod (2^(k+1)))
      exact ⟨fun h => by rw [← h,ZMod.natCast_zmod_val],fun h =>
        by rw [h,ZMod.val_natCast_of_lt hn]⟩
    rw [e]
    exact hm (fiber _ _)
  · rw [show pos k ⁻¹' {n} = ∅ by
          apply Set.eq_empty_of_forall_notMem
          intro x hx
          have e : pos k x = n := hx
          exact hn (e ▸ ZMod.val_lt (residue k x))]
    exact MeasurableSet.empty

theorem pos_lt (k x) : pos k x < 2^(k+1) := ZMod.val_lt _

theorem advance (k) (x : X) :
    pos k (x+1) = (pos k x + 1) % 2^(k+1) := by
  have : Fact (1 < 2^(k+1)) := ⟨by have := Nat.lt_two_pow_self (n := k+1); omega⟩
  rw [pos,residue,show shifted k (x+1) = shifted k x + 1 by unfold shifted; abel,
    map_add,map_one,ZMod.val_add,ZMod.val_one]
  rfl

def Step (x y : X) := y = x + 1

def block (k) : Lists.Block Step (blockIndex k) where
  next x := x+1
  pos := pos k
  borel := by fun_prop
  measurable_pos := pos_borel k
  small x := by rw [block_size]; exact pos_lt k x
  step _ _ := rfl
  rise x h := by rw [block_size] at h; rw [advance,Nat.mod_eq_of_lt h]
  inj _ _ _ _ h := add_right_cancel h
  prev x hx := by
    refine ⟨x-1,?_,sub_add_cancel x 1⟩
    rw [block_size]
    have h := pos_lt k (x-1)
    by_contra! h'
    have e := advance k (x-1)
    rw [sub_add_cancel, show pos k (x-1) + 1 = 2^(k+1) by omega,Nat.mod_self] at e
    exact hx e

theorem end_eq {k x} (he : ¬ pos k x + 1 < 2^(k+1)) :
    PadicInt.toZModPow (k+1) x = ((2^k : ℕ) : ZMod (2^(k+1))) := by
  have hlt := pos_lt k x
  have h : (residue k x) + 1 = 0 := by
    have e : pos k x + 1 = 2^(k+1) := by omega
    have e' := congrArg (Nat.cast (R := ZMod (2^(k+1)))) e
    rw [Nat.cast_add,Nat.cast_one,pos,ZMod.natCast_zmod_val,ZMod.natCast_self] at e'
    exact e'
  rw [residue,shifted,map_sub,map_add,map_natCast,map_one,sub_add_cancel] at h
  have hh : ((2^k : ℕ) : ZMod (2^(k+1))) + ((2^k : ℕ) : ZMod (2^(k+1))) = 0 := by
    rw [← Nat.cast_add,← Nat.mul_two,← pow_succ,ZMod.natCast_self]
  exact add_right_cancel (h.trans hh.symm)

theorem ends_disjoint {i j : ℕ} (hij : i < j) (x : X)
    (hi : ¬ pos i x + 1 < 2^(i+1)) (hj : ¬ pos j x + 1 < 2^(j+1)) : False := by
  have he : PadicInt.toZModPow (i+1) x = 0 := by
    rw [← PadicInt.zmod_cast_comp_toZModPow (i+1) (j+1) (by omega),RingHom.comp_apply,
      end_eq hj,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ hij)
  rw [end_eq hi] at he
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by rw [pow_succ]; have : 0 < 2^i := (by positivity); omega),
    ZMod.val_zero] at h
  exact (by positivity : 0 < 2^i).ne' h

/-- For each point at most one list ends there. -/
theorem stabilizes (x : X) :
    ∀ᶠ k in atTop, (block k).pos x + 1 < blockIndex k + 2 ∧ (block k).next x = x + 1 := by
  change ∀ᶠ k in atTop, pos k x + 1 < blockIndex k + 2 ∧ x + 1 = x + 1
  simp only [block_size,and_true]
  by_cases h : ∃ i, ¬ pos i x + 1 < 2^(i+1)
  · obtain ⟨i,hi⟩ := h
    filter_upwards [eventually_gt_atTop i] with j hj
    exact by_contra (fun he => ends_disjoint hj x hi he)
  · exact Eventually.of_forall fun k => by_contra (fun he => h ⟨k,he⟩)

theorem unbounded : ¬ ∃ n, ∀ k, (block k).pos 0 ≤ n := by
  rintro ⟨n,hn⟩
  let k := n+1
  have hl := Nat.lt_two_pow_self (n := k)
  have h : pos k 0 = 2^k - 1 := by
    have h' : shifted k 0 = ((2^k-1 : ℕ) : X) := by
      rw [shifted,zero_add,Nat.cast_sub (by omega),Nat.cast_one]
    rw [pos,residue,h',map_natCast,ZMod.val_natCast_of_lt (by rw [pow_succ 2 k]; omega)]
  have hh : pos k 0 ≤ n := hn k
  omega

/-- The group acts by integer translation, with generator acting by adding one. -/
local instance : MulAction (Multiplicative ℤ) X where
  smul g x := (g.toAdd : X) + x
  one_smul x := by
    change ((0 : ℤ) : X) + x = x
    simp
  mul_smul g h x := by
    change ((g.toAdd + h.toAdd : ℤ) : X) + x = (g.toAdd : X) + ((h.toAdd : X) + x)
    simp [add_assoc]

def full : TopologicalSpace.PositiveCompacts X := ⟨⟨univ,isCompact_univ⟩,by simp⟩

def μ := Measure.addHaarMeasure full

theorem invariant (z : X) : μ.map (z + ·) = μ :=
  map_add_left_eq_self (Measure.addHaarMeasure full) z

theorem probability : Flow.HasProbability (Multiplicative ℤ) X :=
  ⟨μ,⟨Measure.addHaarMeasure_self (K₀ := full)⟩,fun g => invariant g.toAdd⟩

/-- An equivalent form of the specified mass 2^(-k), avoiding division. -/
theorem residue_mass (k : ℕ) (a : ZMod (2^k)) :
    ((2^k : ℕ) : ENNReal) * μ {x : X | PadicInt.toZModPow k x = a} = 1 := by
  let U := fun b : ZMod (2^k) => {x : X | PadicInt.toZModPow k x = b}
  have equal (b) : μ (U b) = μ (U a) := by
    let t : X := (a.val : X) - ((b : ZMod (2^k)).val : X)
    have e : U b = (t + ·) ⁻¹' U a := by
      ext x
      change PadicInt.toZModPow k x = b ↔ PadicInt.toZModPow k (t + x) = a
      rw [map_add,show t = (a.val : X) - (b.val : X) from rfl,map_sub,map_natCast,
        map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      constructor
      · intro hx
        rw [hx,sub_add_cancel]
      · exact fun h => add_left_cancel (h.trans (sub_add_cancel a b).symm)
    rw [e,← Measure.map_apply (measurable_const_add t) (fiber k a),invariant]
  have cover : (⋃ b, U b) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,rfl⟩
  have disj : Pairwise (Disjoint on U) := by
    intro b c h
    exact Set.disjoint_left.mpr fun x hx hy => h ((Eq.symm hx).trans hy)
  have hc : μ (⋃ b, U b) = 1 := by
    rw [cover]
    exact Measure.addHaarMeasure_self (K₀ := full)
  rw [measure_iUnion disj (fiber k),tsum_fintype] at hc
  simp only [equal,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hc
  exact hc

theorem no_compression (w : X → ℤ) (hm : ∀ g, MeasurableSet {x | w x = g})
    (hi : Injective (fun x => (w x : X) + x))
    (ho : ∀ x, ∃ g : ℤ, (g : X) + x ∉ range (fun y => (w y : X) + y)) : False :=
  probability.no_compression (fun g => measurable_const_add (g.toAdd : X))
    (fun x => Multiplicative.ofAdd (w x)) (fun g => hm g.toAdd) hi ho

end Paper7.Ordering.Dyadic
