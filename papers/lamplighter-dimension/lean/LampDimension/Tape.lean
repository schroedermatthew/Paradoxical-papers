import LampDimension.Moves

/-! # §5.1. Visiting a finite interval of lamps and returning -/
open LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

variable {s m n : ℕ} {g : W}

theorem short_mono (h : short s g) (le : s ≤ m) : short m g := by
  obtain ⟨w,l,e,a⟩ := h
  exact ⟨w,l.trans le,e,a⟩

theorem short_one (s : ℕ) : short s 1 := ⟨[],by simp,by simp,rfl⟩

theorem short_inverse (h : short s g) : short s g⁻¹ := by
  obtain ⟨w,l,e,rfl⟩ := h
  suffices h : short w.length w.prod⁻¹ from short_mono h l
  clear l
  induction w with
  | nil => exact short_one _
  | cons x w ih =>
    have a' : short 1 x⁻¹ := by
      refine ⟨[x⁻¹],le_rfl,?_,by simp⟩
      intro u hu
      rw [List.mem_singleton.mp hu]
      rcases e x (by simp) with rfl|rfl|rfl|rfl <;> simp
    rw [List.prod_cons,mul_inv_rev,List.length_cons]
    exact short_mul (ih (fun u hu => e u (List.mem_cons_of_mem _ hu))) a'

def digit (a : ℤ) : W := ⟨Finsupp.single 0 a,0⟩

theorem digit_cost {z : ℤ} (h : |z| ≤ (m:ℤ)) : short m (digit z) := by
  have bound := abs_le.mp h
  have inc (k : ℕ) : short k (digit (k:ℤ)) :=
    short_mono (show short (0+k+0) (digit (k:ℤ)) from edit_cost 0 k) (by omega)
  by_cases a : 0 ≤ z
  · have b := short_mono (inc z.toNat) (show z.toNat ≤ m by omega)
    rwa [Int.toNat_of_nonneg a] at b
  have b := short_inverse (short_mono (inc (-z).toNat) (show (-z).toNat ≤ m by omega))
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -z)] at b
  have e : (digit (-z))⁻¹ = digit z := by
    apply Lamp.ext
    · change -translate ((1:ℕ)*(-(0:ℤ))) (Finsupp.single 0 (-z)) = Finsupp.single 0 z
      ext j
      by_cases a : j = 0 <;> simp [a]
    · rfl
  rwa [e] at b

def tape : ℕ → (ℕ → ℤ) → W
  | 0, _ => 1
  | n+1, d => digit (d 0) * (T 1 * tape n (fun i => d (i+1)) * T (-1))

theorem tape_height (n : ℕ) (d : ℕ → ℤ) : (tape n d).height = 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [tape,mul_height,digit,T,ih]

theorem tape_at (n : ℕ) (d : ℕ → ℤ) (j : ℤ) :
    (tape n d).lamps j = if 0 ≤ j ∧ j < n then d j.toNat else 0 := by
  induction n generalizing d j with
  | zero => simp [tape]
  | succ n ih =>
    rw [tape]
    by_cases e : j = 0
    · subst j
      simp [digit,mul_lamps,T,ih]
    · simp [digit,mul_lamps,T,e,ih]
      split_ifs <;> first | omega | congr 1; omega

/-- n edits per pass at cost m per site, and exactly two trips over n−1 edges. -/
theorem tape_cost (n : ℕ) (d : ℕ → ℤ) (small : ∀ i < n, |d i| ≤ (m:ℤ)) :
    short (m*n+2*(n-1)) (tape n d) := by
  induction n generalizing d with
  | zero => exact short_one _
  | succ n ih =>
    rw [tape]
    have a := digit_cost (small 0 (by omega))
    have b := ih (fun i => d (i+1)) (fun i hi => small _ (by omega))
    by_cases e : n = 0
    · subst n
      have inv : T 1 * T (-1) = 1 := by rw [← T_add]; norm_num; rfl
      simpa [tape,inv] using a
    have l : short 1 (T 1) := short_T (by decide) (by decide)
    have r : short 1 (T (-1)) := short_T (by decide) (by decide)
    exact short_mono (short_mul a (short_mul (short_mul l b) r)) (by rw [Nat.mul_succ]; omega)

theorem equal_height {x y : W} (e : x.height = y.height) :
    (y*x⁻¹).height = 0 ∧ (y*x⁻¹).lamps = y.lamps - x.lamps := by
  have inv : (x⁻¹).lamps = -translate ((1:ℕ)*(-x.height)) x.lamps := rfl
  constructor
  · show y.height + -x.height = 0
    omega
  rw [mul_lamps,inv]
  simp [e,translate_translate,sub_eq_add_neg]

end LampDimension
