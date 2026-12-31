import Paper8.SolenoidFourier

/-! Rational independence with 1 implies simultaneous density at
every finite collection of coordinates. -/

open Finset UnitAddTorus
noncomputable section
namespace Paper8.Solenoid

def Independent (θ : ℕ → ℝ) : Prop :=
  LinearIndependent ℚ (fun i : Option ℕ => i.elim 1 θ)

variable {ι : Type} [Fintype ι]

lemma fourier_sum (n : ι → ℤ) (x : ι → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) =
    (AddCircle.toCircle ((↑(∑ i, n i • x i) : UnitAddCircle)) : ℂ) := by
  simp only [mFourier,ContinuousMap.coe_mk,AddCircle.fourier_apply,← AddCircle.coe_zsmul]
  generalize (univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddCircle.coe_add,AddCircle.toCircle_add,Circle.coe_mul,ih]

theorem simultaneously {θ : ℕ → ℝ} (h : Independent θ)
    (i : ι → ℕ) (hi : Function.Injective i) :
    DenseRange (fun n : ℤ => n • (fun j => (θ (i j) : UnitAddCircle))) := by
  classical
  refine torus_dense _ (fun n hn he => hn ?_)
  rw [fourier_sum] at he
  have eq : (↑(∑ j, n j • θ (i j)) : UnitAddCircle) = 0 :=
    AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective (by
      rw [AddCircle.toCircle_zero,Circle.coe_one]; exact he))
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp eq
  have inj : Function.Injective (Option.map i) := by
    rintro (_|j) (_|k) h' <;> simp_all only [Option.map_none,Option.map_some,
      Option.some.injEq,hi.eq_iff,reduceCtorEq]
  have lin : LinearIndependent ℚ ((fun j : Option ℕ => j.elim 1 θ) ∘ Option.map i) :=
    LinearIndependent.comp h _ inj
  let g : Option ι → ℚ := fun j => j.elim (-(z : ℚ)) (fun k => n k)
  have sm : ∑ j, g j • ((fun j : Option ℕ => j.elim 1 θ) ∘ Option.map i) j = (0 : ℝ) := by
    rw [Fintype.sum_option]
    change (-(z:ℚ)) • (1:ℝ) + ∑ j, (n j : ℚ) • θ (i j) = 0
    simp only [neg_smul,Int.cast_smul_eq_zsmul,hz,neg_add_cancel]
  funext j
  have := Fintype.linearIndependent_iff.mp lin g sm (some j)
  exact_mod_cast (show (n j : ℚ) = 0 from this)

end Paper8.Solenoid
