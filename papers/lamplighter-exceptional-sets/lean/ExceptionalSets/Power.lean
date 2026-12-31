import ExceptionalSets.Integral

/-! # §3. Choosing a power and completing Lemma 4 -/

noncomputable section
open IntermediateField
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

theorem bits_gap (z : ℂ) (hz : 2 ≤ ‖z‖) (n) {v w : Fin n → Bool} (h : v ≠ w) :
    1 ≤ ‖bits z n v - bits z n w‖ := by
  induction n with
  | zero => exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    by_cases ht : (fun i : Fin n => v i.succ) = (fun i => w i.succ)
    · have ne := bits_head h ht
      rw [bits,bits,ht]
      cases a : v 0 <;> cases b : w 0 <;> simp_all
    have step := ih ht
    let a : ℂ := if v 0 then 1 else 0
    let b : ℂ := if w 0 then 1 else 0
    have ab : ‖b-a‖ ≤ 1 := by
      unfold a b
      split <;> split <;> simp
    rw [bits,bits,show ∀ x y : ℂ, (a+z*x)-(b+z*y) = z*(x-y)-(b-a) from
      fun _ _ => by ring]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_mul]
    linarith [mul_le_mul hz step (by norm_num) (norm_nonneg _)]

/-- Passage to a number field is needed only if there was a collision at h = 1. -/
theorem independent_power (β : ℤ_[p]ˣ) (order : ∀ n : ℕ, 0 < n → β^n ≠ 1) :
    ∃ h, 1 ≤ h ∧ Independent β h := by
  by_cases direct : Independent β 1
  · exact ⟨1,le_rfl,direct⟩
  let z : ℚ_[p] := β.val
  have hi : IsIntegral ℤ z := collision_integral β direct
  let K := ℚ⟮z⟯
  let : NumberField K := {
    to_charZero := ℚ⟮z⟯.charZero
    to_finiteDimensional := adjoin.finiteDimensional hi.tower_top }
  let y : K := ⟨z,mem_adjoin_simple_self ℚ z⟩
  have eq : algebraMap K ℚ_[p] y = PadicInt.Coe.ringHom β.val := rfl
  have hy : y ≠ 0 := by
    intro h
    rw [h,map_zero] at eq
    have e : β.val = 0 := Subtype.ext eq.symm
    exact β.ne_zero e
  have big : ∃ φ : K →+* ℂ, 1 < ‖φ y‖ := by
    by_contra! small
    obtain ⟨n,hn,e⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hy
      (coe_isIntegral_iff.mp hi) small
    have f := congrArg (algebraMap K ℚ_[p]) e
    rw [map_pow,eq,← map_pow,map_one] at f
    apply order n hn
    apply Units.ext
    exact Subtype.ext f
  obtain ⟨φ,hφ⟩ := big
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt 2 hφ
  have pos : h ≠ 0 := fun e => by norm_num [e] at hh
  refine ⟨h,Nat.one_le_iff_ne_zero.mpr pos,?_⟩
  intro n v w e
  rw [binary_eq,binary_eq] at e
  have a := congrArg PadicInt.Coe.ringHom e
  rw [bits_map,bits_map,map_pow,← eq,← map_pow,← bits_map,← bits_map] at a
  have b := (algebraMap K ℚ_[p]).injective a
  have c := congrArg φ b
  rw [bits_map,bits_map,map_pow] at c
  by_contra ne
  have sep := bits_gap (φ y ^ h) (by rw [norm_pow]; exact hh.le) n ne
  norm_num [c] at sep

/-- Lemma 4. No compactness, nor a congruence restriction on β, is needed here. -/
theorem lemma4 (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (order : ∀ n : ℕ, 0 < n → β^n ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y, Blocks (normalized u β b) Y →
      ∀ s : ℕ, 1 ≤ s → c*(p:ℝ)^s / s ≤ count s Y := by
  obtain ⟨_,_,h⟩ := independent_power β order
  exact lemma4_of_independent u β b h

end ExceptionalSets
