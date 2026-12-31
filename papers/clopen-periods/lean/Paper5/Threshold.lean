import Paper5.Period
import Paper5.Tagged

/-! # Theorem A(b). Count the pieces at each endpoint. For sufficiency
we complement a variable stack before moving to the least threshold. -/

noncomputable section
open Classical Finset
namespace Paper5

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  {m n i j k q : ℕ}

theorem Equidecomp.dvd (h : Equidecomp Γ X m n) : (period Γ X : ℤ) ∣ (n : ℤ) - m := by
  obtain ⟨J, _, A, g, ha, hp, hq⟩ := (equidecomp_iff.mp h).symm
  let f : J → C(X, ℤ) := fun i => ⟨fun x => stack (A i) 1 x,
    ((stack_lc (ha i) 1).comp (fun t => (t : ℤ))).continuous⟩
  apply (period_dvd_iff _ _ _).mpr
  have eq : ((n : ℤ) - m) • (1 : C(X, ℤ)) = ∑ i, (f i - pull (g i)⁻¹ (f i)) := by
    ext x
    have step (i : J) : (pull (g i)⁻¹ (f i)) x = (stack (motion (g i) '' A i) 1 x : ℤ) := by
      have mem : x ∈ motion (g i) '' A i ↔ (g i)⁻¹ • x ∈ A i :=
        ⟨fun ⟨y,u,e⟩ => by rw [← e, motion_apply, inv_smul_smul]; exact u,
          fun u => ⟨_, u, smul_inv_smul _ _⟩⟩
      by_cases hx : (g i)⁻¹ • x ∈ A i <;> simp [f, stack, mem, hx]
    simp only [_root_.sum_apply, _root_.sub_apply, step, sum_sub_distrib]
    change _ = (∑ i, (stack (A i) 1 x : ℤ)) - _
    rw [← Nat.cast_sum, ← Nat.cast_sum, hp, hq]
    simp [height]
  rw [eq]
  exact (differences Γ X).sum_mem fun i _ => sub_pull_mem _ _

theorem Equidecomp.symm (h : Equidecomp Γ X m n) : Equidecomp Γ X n m :=
  equidecomp_iff.mpr (equidecomp_iff.mp h).symm

theorem Equidecomp.trans (h : Equidecomp Γ X m n) (t : Equidecomp Γ X n k) :
    Equidecomp Γ X m k :=
  equidecomp_iff.mpr ((equidecomp_iff.mp h).trans (equidecomp_iff.mp t))

theorem Equidecomp.add (h : Equidecomp Γ X m n) (t : Equidecomp Γ X i j) :
    Equidecomp Γ X (m+i) (n+j) :=
  equidecomp_iff.mpr ((equidecomp_iff.mp h).add (equidecomp_iff.mp t))

variable [CompactSpace X]

theorem Equidecomp.refl (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [CompactSpace X] (m : ℕ) : Equidecomp Γ X m m :=
  equidecomp_iff.mpr (Moves.refl Γ (.const m))

theorem Equidecomp.add_right (h : Equidecomp Γ X m n) (k : ℕ) :
    Equidecomp Γ X (m+k) (n+k) := h.add (.refl Γ X k)

theorem Equidecomp.lift (h : Equidecomp Γ X q (q+k)) (hi : q ≤ i) :
    Equidecomp Γ X i (i+k) := by
  convert h.add_right (i-q) using 1 <;> omega

theorem Equidecomp.iterate (h : Equidecomp Γ X q (q+k)) (hi : q ≤ i) (t : ℕ) :
    Equidecomp Γ X i (i+t*k) := by
  induction t with
  | zero => simpa using Equidecomp.refl Γ X i
  | succ t ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact ih.trans (h.lift (by omega))

/-- Every sum of differences is a difference of the heights of two
clopen equidecomposable stacks. -/
theorem moves_of_mem {f : C(X, ℤ)} (hf : f ∈ differences Γ X) :
    ∃ p q : X → ℕ, IsLocallyConstant p ∧ IsLocallyConstant q ∧ Moves Γ p q ∧
      ∀ x, (p x : ℤ) - q x = f x := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨g, h, rfl⟩ := hf
    have hl := (IsLocallyConstant.iff_continuous _).mpr h.continuous
    obtain ⟨a, ha⟩ := hl.range_finite.bddBelow
    let p := fun x => (h x - a).toNat
    have hp : IsLocallyConstant p := hl.comp fun n => (n - a).toNat
    refine ⟨p, fun x => p (g • x), hp, hp.comp_continuous (continuous_const_smul g),
      by simpa using Moves.shift g⁻¹ hp, fun x => ?_⟩
    change ((h x - a).toNat : ℤ) - (h (g • x) - a).toNat = h x - h (g • x)
    have h₁ : a ≤ h x := ha (Set.mem_range_self x)
    have h₂ : a ≤ h (g • x) := ha (Set.mem_range_self (g • x))
    omega
  | zero => exact ⟨_, _, .const 0, .const 0, Moves.refl Γ (.const 0), by simp⟩
  | add f g _ _ ih ik =>
    obtain ⟨p,q,hp,hq,h,e⟩ := ih
    obtain ⟨r,s,hr,hs,t,u⟩ := ik
    refine ⟨_, _, hp.add hr, hq.add hs, h.add t, fun x => ?_⟩
    rw [_root_.add_apply, ← e, ← u, Pi.add_apply, Pi.add_apply]
    omega
  | neg f _ ih =>
    obtain ⟨p,q,hp,hq,h,e⟩ := ih
    exact ⟨q,p,hq,hp,h.symm,fun x => by rw [_root_.neg_apply, ← e]; omega⟩

/-- Equation (4), for any nonnegative constant in the subgroup. -/
theorem stable_of_dvd (hd : period Γ X ∣ k) : ∃ n ≥ 1, Equidecomp Γ X n (n+k) := by
  obtain ⟨p,q,_,hq,h,e⟩ := moves_of_mem ((period_dvd_nat Γ X k).mp hd)
  obtain ⟨m,hm⟩ := hq.range_finite.bddAbove
  let d := fun x => m+1 - q x
  have hl : IsLocallyConstant d := hq.comp fun t => m+1 - t
  have es : q+d = height X (m+1) := by
    ext x
    have : q x ≤ m := hm (Set.mem_range_self x)
    simp only [Pi.add_apply,d,height]
    omega
  have et : p+d = height X (m+1+k) := by
    ext x
    have : q x ≤ m := hm (Set.mem_range_self x)
    have ex := e x
    simp at ex
    simp only [Pi.add_apply,d,height]
    omega
  refine ⟨m+1, by omega, equidecomp_iff.mpr ?_⟩
  rw [← es, ← et]
  exact h.symm.add (Moves.refl Γ hl)

/-- Raise both starting counts by the same multiple of a known increment.
This is the two-sided iteration from §2.1. -/
theorem Equidecomp.lower_period (h : Equidecomp Γ X q (q+k)) (hk : 0 < k) :
    Equidecomp Γ X q (q + period Γ X) := by
  obtain ⟨n, _, he⟩ := stable_of_dvd (Γ := Γ) (X := X) (dvd_refl _)
  have hl : n ≤ q + n*k := by
    have := Nat.mul_le_mul_left n hk
    omega
  have h₁ := (h.iterate le_rfl n).trans (he.lift hl)
  have h₂ := h.iterate (i := q + period Γ X) (by omega) n
  rw [add_right_comm] at h₂
  exact h₁.trans h₂.symm

theorem Equidecomp.congruent (h : Equidecomp Γ X q (q+k)) (hi : q ≤ i) (hj : q ≤ j)
    (hd : (k : ℤ) ∣ (j : ℤ) - i) : Equidecomp Γ X i j := by
  have step : ∀ a b, q ≤ a → a ≤ b → (k : ℤ) ∣ (b : ℤ) - a → Equidecomp Γ X a b := by
    intro a b ha hab d
    rw [← Int.ofNat_sub hab, Int.natCast_dvd_natCast] at d
    obtain ⟨t, ht⟩ := d
    convert h.iterate ha t using 1
    rw [mul_comm t, ← ht]
    omega
  rcases le_total i j with le | le
  · exact step _ _ hi le hd
  · exact (step _ _ hj le (by rw [← neg_sub]; exact dvd_neg.mpr hd)).symm

/-- The first count that can be enlarged by a positive number. -/
def Changes (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (q : ℕ) : Prop :=
  1 ≤ q ∧ ∃ r > 0, Equidecomp Γ X q (q+r)

/-- Theorem A(b), including the characterization of the first threshold. -/
theorem theoremA_b (hk : 0 < period Γ X) :
    ∃ q, IsLeast {s | Changes Γ X s} q ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j →
        (Equidecomp Γ X i j ↔ q ≤ i ∧ q ≤ j ∧ (period Γ X : ℤ) ∣ (j : ℤ) - i) := by
  obtain ⟨n,hn,he⟩ := stable_of_dvd (Γ := Γ) (X := X) (dvd_refl _)
  have ex : ∃ t, Changes Γ X t := ⟨n,hn,_,hk,he⟩
  let q := Nat.find ex
  have first : IsLeast {s | Changes Γ X s} q :=
    ⟨Nat.find_spec ex, fun _ ht => Nat.find_min' ex ht⟩
  obtain ⟨_,r,hr,hq⟩ := (show Changes Γ X q from first.1)
  have low : ∀ a b, 1 ≤ a → a < b → Equidecomp Γ X a b → q ≤ a := by
    intro a b ha hab h
    exact first.2 (show Changes Γ X a from
      ⟨ha, b-a, by omega, by rw [Nat.add_sub_of_le hab.le]; exact h⟩)
  refine ⟨q, first, fun i j hi hj ne => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨?_, ?_, h.dvd⟩ <;> rcases lt_or_gt_of_ne ne with lt | gt
    · exact low _ _ hi lt h
    · exact (low _ _ hj gt h.symm).trans gt.le
    · exact (low _ _ hi lt h).trans lt.le
    · exact low _ _ hj gt h.symm
  · rintro ⟨li,lj,d⟩
    exact (hq.lower_period hr).congruent li lj d

theorem infinite_iff_equal (hk : period Γ X = 0) :
    Equidecomp Γ X i j ↔ i = j := by
  constructor
  · intro h
    have h' := h.dvd
    rw [hk, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h'
    exact_mod_cast h'.symm
  · rintro rfl
    exact .refl _ _ _

end Paper5
