import Paper7.FreePoles

/-! # §7.6. Uniform convergence off a repelling neighborhood -/

open Function Set Filter Topology
namespace Paper7.Poles

/-- The inclusion for positive powers also controls inverse powers by
taking complements. We record both directions explicitly. -/
structure NorthSouth {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (a b : X) : Prop where
  ne : a ≠ b
  pos : f a = a
  neg : f b = b
  powers : ∀ U ∈ 𝓝 a, ∀ V ∈ 𝓝 b, ∀ᶠ n : ℕ in atTop, ∀ x,
    (x ∉ V → (f ^ n) x ∈ U) ∧ (x ∉ U → (f⁻¹ ^ n) x ∈ V)

theorem cylinder {b : Bool} {U : Set Bits} (u : U ∈ 𝓝 (point b)) :
    ∃ n : ℕ, ∀ x : Bits, (∀ j < n, x j = b) → x ∈ U := by
  by_contra! bad
  choose x hx hn using bad
  have t : Tendsto x atTop (𝓝 (point b)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n h
    exact (hx n j h).symm
  obtain ⟨m,hm⟩ := (t.eventually u).exists
  exact hn m hm

theorem first {x : Bits} {j : ℕ} (hj : x j = false) (n : ℕ) (h : j ≤ n) :
    (shift ^ n) x 0 = false := by
  induction n generalizing x j with
  | zero =>
    have : j = 0 := by omega
    simpa [this] using hj
  | succ n ih =>
    rw [pow_succ,Homeomorph.mul_apply]
    by_cases h0 : x 0 = false
    · exact ih (j := 0) (by change step false x 0 = _; simp [step,h0]) (Nat.zero_le _)
    by_cases h1 : x 1 = false
    · exact ih (j := 0) (by change step false x 0 = _; simp [step,h0,h1]) (Nat.zero_le _)
    cases j with
    | zero => exact (h0 hj).elim
    | succ j =>
      apply ih (j := j) _ (by omega)
      change step false x j = _
      rw [step,ite_eq_right h0,ite_eq_right h1]
      exact hj

theorem grow {x : Bits} (h : x 0 = false) (n : ℕ) :
    ∀ j ≤ n, (shift ^ n) x j = false := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    simpa [this]
  | succ n ih =>
    intro j hj
    rw [pow_succ',Homeomorph.mul_apply]
    change step false _ j = false
    rw [step,ite_eq_left (ih 0 (Nat.zero_le _))]
    cases j with
    | zero => rfl
    | succ j => exact ih j (by omega)

theorem dynamics : NorthSouth shift (point false) (point true) := by
  refine ⟨fun e => Bool.false_ne_true (congrFun e 0),?_,?_,?_⟩
  · change step false (point false) = _
    rw [step,ite_eq_left (by rfl)]
    exact eta (point false)
  · change step false (point true) = _
    rw [step,ite_eq_right (by decide),ite_eq_right (by decide)]
    rfl
  intro U hu V hv
  obtain ⟨m,u⟩ := cylinder hu
  obtain ⟨k,v⟩ := cylinder hv
  filter_upwards [eventually_ge_atTop (m+k)] with n hn
  have forward (x : Bits) (out : x ∉ V) : (shift ^ n) x ∈ U := by
    have fail : ¬ ∀ j < k, x j = true := fun a => out (v x a)
    push Not at fail
    obtain ⟨j,hj,h⟩ := fail
    have h0 := first (x := x) (j := j) (by simpa using h) k hj.le
    rw [← Nat.sub_add_cancel (show k ≤ n by omega),pow_add,Homeomorph.mul_apply]
    exact u _ (fun i hi => grow h0 _ _ (by omega))
  intro x
  refine ⟨forward x,fun h => ?_⟩
  by_contra e
  have d := forward _ e
  rw [inv_pow,← Homeomorph.mul_apply,mul_inv_cancel,Homeomorph.one_apply] at d
  exact h d

end Paper7.Poles
