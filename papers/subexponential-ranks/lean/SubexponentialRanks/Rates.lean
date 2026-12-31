import SubexponentialRanks.Count

/-! # §6.3. All positive upper rates from the subdivision count -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X : Type} {R : X → X → Prop}

theorem segment_walk {z : ℕ → X} (a : Ray R z) (n : ℕ) :
    List.ofFn (fun j : Fin (n+1) => z j.val) ∈ walks R n (z 0) := by
  induction n generalizing z with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks,List.ofFn_succ]
    exact mem_image_of_mem _ (mem_iUnion₂.mpr
      ⟨z 1,a 0,ih (z := fun j => z (j+1)) (fun j => a (j+1))⟩)

theorem segment_bound {K : ℕ} (h : Delays R K) (p : 0 < K)
    (A : Set X) (w : X → ℕ) (i n : ℕ) (x : X) :
    (prefixes R A w i n x).ncard ≤ 2^((n+K-1)/K) := by
  refine le_trans (ncard_le_ncard_of_injOn List.ofFn ?_
    List.ofFn_injective.injOn (h.walks_finite n x)) (equation3 h p n x)
  rintro v ⟨z,rfl,r,_,t⟩
  rw [show v = fun j => z j.val from funext t]
  exact segment_walk r n

theorem rate {K : ℕ} (h : Delays R K) (p : 0 < K) {δ : ℝ} (k : 1/(K:ℝ) < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set X) (w : X → ℕ) (i : ℕ) (x : X),
    Real.logb 2 (1+((prefixes R A w i n x).ncard:ℝ))/n < δ := by
  have d : 0 < δ - 1/(K:ℝ) := sub_pos.mpr k
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2/(δ-1/(K:ℝ))))] with n pos big A w i x
  have l := (div_lt_iff₀ d).mp big
  let m := (n+K-1)/K
  have a : ((prefixes R A w i n x).ncard:ℝ) ≤ 2^m := by
    exact_mod_cast segment_bound h p A w i n x
  have b : Real.logb 2 (1+((prefixes R A w i n x).ncard:ℝ)) ≤ ((m+1:ℕ):ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      Real.rpow_natCast] 
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := m)]
  have c : (m:ℝ) ≤ (n:ℝ)/K + 1 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by exact_mod_cast p : (0:ℝ) < K)]
    have y : m*K ≤ n+K := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have z : (m:ℝ)*K ≤ (n:ℝ)+K := by exact_mod_cast y
    linarith
  rw [div_lt_iff₀ (Nat.cast_pos.mpr pos)]
  push_cast at b
  rw [mul_sub,← mul_div_assoc,mul_one] at l
  linarith

end SubexponentialRanks
