import FiniteDeadlines.Folner
import FiniteDeadlines.Examples
import FiniteDeadlines.Intervals

/-! # §§1, 3 and 5. Actual Reiter probabilities on each of the example groups -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Samples

open FiniteDeadlines.Lattice LampSpeed.Phase
variable {m : ℕ}

def cube (m n : ℕ) : Finset (Grid m) :=
  (Fintype.piFinset (fun _ : Fin m => Icc (-(n:ℤ)) n)).image Multiplicative.ofAdd

theorem inside (g : Grid m) (n : ℕ) : g ∈ cube m n ↔ ∀ i, |g.toAdd i| ≤ n := by
  constructor
  · rintro h i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hx i))
  exact fun h => mem_image.mpr ⟨g.toAdd,Fintype.mem_piFinset.mpr fun i =>
    mem_Icc.mpr (abs_le.mp (h i)),rfl⟩

theorem size (m n : ℕ) : (cube m n).card = (2*n+1)^m := by
  rw [cube,card_image_of_injective _ Multiplicative.ofAdd.injective,Fintype.card_piFinset]
  have c : ((n:ℤ)+1 + (n:ℤ)).toNat = 2*n+1 := by omega
  simp [Int.card_Icc,c]

def squares (m n : ℕ) := flat (cube m n)
  ⟨1,(inside _ _).mpr fun _ => by change |(0:ℤ)| ≤ n; simp⟩

theorem cubes_reiter (m : ℕ) : Reiter (squares m) := by
  intro g ε p
  obtain ⟨r,h⟩ := upper_box (Set.finite_singleton g.toAdd)
  have top : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := (Nat.cast : ℕ → ℝ))
      (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => (1-2*(r:ℝ)/(2*(n:ℝ)+1))^m) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (top.const_div_atTop (2*(r:ℝ)))).pow m
  filter_upwards [eventually_ge_atTop r,lim.eventually (lt_mem_nhds
    (show (1:ℝ)-ε < 1 by linarith))] with n hn e
  unfold squares
  apply bound (L := cube m (n-r))
  · intro x hx
    exact (inside _ _).mpr fun i => ((inside _ _).mp hx i).trans (by omega)
  · intro x hx
    apply (inside _ _).mpr
    intro i
    have a := abs_le.mp ((inside _ _).mp hx i)
    have b := abs_lt.mp (h _ rfl i)
    change |x.toAdd i + -g.toAdd i| ≤ n
    rw [abs_le]
    omega
  rw [size,size]
  push_cast [Nat.cast_sub hn]
  rw [← lt_div_iff₀ (by positivity),← div_pow]
  have eq : (2*((n:ℝ)-r)+1)/(2*n+1) = 1-2*r/(2*n+1) := by field_simp;ring
  rw [eq]
  exact e

theorem direct_reiter : ∃ μ : ℕ → Sample Direct, Reiter μ :=
  exists_reiter (fun a : Direct => a.toAdd 0) (fun _ _ => rfl)
    (Multiplicative.ofAdd (Finsupp.single 0 1)) Finsupp.single_eq_same
    (fun x y _ _ => mul_comm x y)

theorem lamp_reiter : ∃ μ : ℕ → Sample W, Reiter μ :=
  exists_reiter Lamp.height mul_height (tau 1) rfl fun x y hx hy =>
    Lamp.ext (by simp [mul_lamps,hx,hy,add_comm]) (by simp [hx,hy])

open Clockwork

theorem interval_reiter : Reiter uniform := by
  intro g ε pos
  let r := g.toAdd.natAbs
  obtain ⟨k,large⟩ := exists_nat_gt (2*(r:ℝ)/ε)
  rw [div_lt_iff₀ pos] at large
  filter_upwards [eventually_ge_atTop (k+2*r)] with n hn
  let Q := (range (n+1)).image line
  have non : Q.Nonempty := ⟨line 0,mem_image_of_mem line (mem_range.mpr (by omega))⟩
  have card : Q.card = n+1 := by unfold Q; rw [card_image_of_injective _ line_injective,card_range]
  have eq : uniform n = flat Q non := by
    unfold uniform flat
    simp only [card,Nat.cast_succ]
    rfl
  rw [eq]
  apply bound (L := (Icc r (n-r)).image line)
  · exact image_mono line (fun i hi => mem_range.mpr (by have := mem_Icc.mp hi; omega))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_Icc.mp hi
    have eqg : r = g.toAdd.natAbs := rfl
    refine mem_image.mpr ⟨((i:ℤ)-g.toAdd).toNat,mem_range.mpr (by omega),?_⟩
    apply Multiplicative.toAdd.injective
    change (((i:ℤ)-g.toAdd).toNat:ℤ) = (i:ℤ) + -g.toAdd
    omega
  rw [card,card_image_of_injective _ line_injective,Nat.card_Icc,
    Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega)]
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  nlinarith

end Samples
end FiniteDeadlines
