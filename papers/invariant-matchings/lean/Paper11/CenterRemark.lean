import Paper11.OutwardChoice
import Paper11.StarSpectra

/-!
# Paper 11: remarks on the loads at the centers (end of Section 12)

For each center in `L` there is a Borel perfect matching on `d` copies for which the first arms at this center have the total load `d` instead of `d / q`. So no center is good for all
covers. For `d = 4` and `q = 2` we write out the loads of the four arms.
-/

namespace Paper11

open Set Function MeasureTheory Paper3

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q) (θ : X.Choices)

include X in
/-- Different arms have different names. -/
theorem armName_inj {e : Bool} {i j : Fin p.d} (h : armName e i = armName e j) : i = j := by
  have v : X.V := X.univ_nonempty.choose
  have h1 := X.colV_arm e i v
  rw [h, X.colV_arm e j v] at h1
  exact (Fin.castSucc_injective _ h1).symm

/-- **Why the exceptional set depends on the cover** (Section 12). For every center `v` in `L` there is a Borel perfect load for `k = d` whose first `n` loads at `v` sum to `d`, which is
strictly greater than `d / q`. The load is the unit load outside a countable set. -/
theorem exceptional_set_depends (hF : (X.sys θ).Forest) {v : X.V} (hv : v ∈ X.LV) :
    ∃ f : Names p → X.V → ℕ, Perfect (X.sys θ) p.d f ∧ (∀ i, IsBorelMap (f i)) ∧ (∑ j : Fin p.d, if j.1 < n then f (armName false j) v else 0) = p.d ∧
      p.d < q * (∑ j : Fin p.d, if j.1 < n then f (armName false j) v else 0) ∧
        ∃ C : Set X.V, C.Countable ∧ ∀ y ∉ C, ∀ i, f i y = (by classical exact if y ∈ (X.sys θ).act i then 1 else 0) := by
  classical
  obtain ⟨c, rfl⟩ := X.LV_subset hv
  have hd := p.three_le
  let j₀ : Fin p.d := ⟨0, by omega⟩
  have h₀ : X.ce false c ∈ (X.sys θ).act (armName false j₀) := (X.mem_arm_ce θ).2 rfl
  obtain ⟨f, h1, h2, h3, h4, C, hC, h5⟩ := exists_outward hF (d := p.d) (by omega) (X.card_act θ) (fun i => ((X.top_sys θ).clopen i).1.measurableSet) h₀
  have h6 : (∑ j : Fin p.d, if j.1 < n then f (armName false j) (X.ce false c) else 0) = p.d := by
    rw [Finset.sum_eq_single j₀]
    · rw [ite_eq_left (show j₀.1 < n from X.hn), h3]
    · intro j _ hj
      have h7 : armName (p := p) false j ≠ armName false j₀ := fun h => hj (X.armName_inj h)
      rw [h4 _ h7, ite_self]
    · exact fun h => (h (Finset.mem_univ _)).elim
  refine ⟨f, h1, fun i => isBorelMap_iff_measurable.2 (h2 i), h6, ?_, C, hC, fun y hy i => h5 y hy i⟩
  rw [h6]
  have h7 := X.hq
  nlinarith

/-! ### Four arms -/

/-- The two arms with a positive coefficient and the other two arms, for `d = 4`. -/
theorem sum_four {M : Type} [AddCommMonoid M] (hp : p.d = 4) (g : Fin p.d → M) : ∑ j, g j = g (Fin.cast hp.symm 0) + g (Fin.cast hp.symm 1) + g (Fin.cast hp.symm 2) + g (Fin.cast hp.symm 3) := by
  rw [← Equiv.sum_comp (finCongr hp.symm), Fin.sum_univ_four]; rfl

/-- **The opening example at the centers** (Section 12): for `d = 4` and `q = 2` the loads of a Borel cover satisfy `l₁ + l₂ = l₃ + l₄ = k / 2` almost everywhere on `L`. -/
theorem four_arms (hp : p.d = 4) (X : Star p 2 2) {θ : X.Choices} (hθ : ∀ R, IsClopen R → ∀ ε : ℝ, 0 < ε → θ ∈ X.Approx R ε) {s : Bool} {k : ℕ} {f : Names p → X.V → ℕ}
    (hf : Covers (X.sys θ) X.sideV s k f) (hb : ∀ i, IsBorelMap (f i)) : ∀ᵐ v ∂(X.vol.restrict X.LV),
      2 * (f (armName false (Fin.cast hp.symm 0)) v + f (armName false (Fin.cast hp.symm 1)) v) = k ∧
        2 * (f (armName false (Fin.cast hp.symm 2)) v + f (armName false (Fin.cast hp.symm 3)) v) = k := by
  have h1 := X.aePerfect_of_covers θ hf fun i => isBorelMap_iff_measurable.1 (hb i)
  filter_upwards [X.loads_on_L h1 hθ, ae_restrict_of_ae h1.total, ae_restrict_mem X.isClosed_LV.measurableSet] with v h2 h3 h4
  obtain ⟨c, rfl⟩ := X.LV_subset h4
  rw [X.sum_center h1, sum_four hp] at h3
  rw [sum_four hp] at h2
  -- the first two arms are those with a positive coefficient
  have h5 : ∀ (i : Fin 4) (a : ℕ), (if (Fin.cast hp.symm i).1 < 2 then a else 0) = if i.1 < 2 then a else 0 := fun _ _ => rfl
  rw [h5, h5, h5, h5, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h2
  omega

/-- **The choice `1, 0, 1, 0`** (Section 12): for `d = 4` and `q = 2`, if `2` is an entry of the generator vector of a side, then there is a Borel load that covers this side on two copies
and has the loads `1, 0, 1, 0` on the arms at every center of side `0`. -/
theorem four_arms_choice (hp : p.d = 4) (X : Star p 2 2) (θ : X.Choices) {s : Bool} {b : Fin p.d} (hb : p.av s b = 2) :
    ∃ f : Names p → X.V → ℕ, Covers (X.sys θ) X.sideV s 2 f ∧ (∀ i, IsBorelMap (f i)) ∧ ∀ c : X.Ctr false,
      f (armName false (Fin.cast hp.symm 0)) (X.ce false c) = 1 ∧ f (armName false (Fin.cast hp.symm 1)) (X.ce false c) = 0 ∧
        f (armName false (Fin.cast hp.symm 2)) (X.ce false c) = 1 ∧ f (armName false (Fin.cast hp.symm 3)) (X.ce false c) = 0 := by
  have h1 : Exact (X.sys θ) X.sideV s 2 (X.lift θ (Frame.flowRecipe (p.entryFlow 0 s b) X.J (X.low 2)).load 2) := by
    have h2 := X.exact_lift θ (Frame.Recipe.isLoad (r := Frame.flowRecipe (p.entryFlow 0 s b) X.J (X.low (p.av s b)))) (k := p.av s b) (by rw [hb]) (fun t x => Frame.Recipe.sum_K _ t x)
      fun y hy => Frame.entry_sums X.J 0 _ s b y fun t x h => (hy t x h).elim
    rwa [hb] at h2
  have h3 : Piecewise (X.sys θ) X.zonesV (X.lift θ (Frame.flowRecipe (p.entryFlow 0 s b) X.J (X.low 2)).load 2) := X.piecewise_lift θ (Frame.flow_piecewise X.J _ (X.low_lc _))
  refine ⟨_, h1.covers, fun i => ?_, fun c => ?_⟩
  · -- the fibers are `F_σ`
    intro v
    obtain ⟨F, hF, h5⟩ := X.zonesV.fiber_fsigma X.basis_V (fun j => h3.lc j i) v
    rw [h5]
    exact MeasurableSet.iUnion fun m => (hF m).measurableSet
  · have h4 : ∀ j : Fin p.d, X.lift θ (Frame.flowRecipe (p.entryFlow 0 s b) X.J (X.low 2)).load 2 (armName false j) (X.ce false c) = if j.1 % 2 = 0 then 1 else 0 := fun j => by
      rw [X.lift_arm]
      by_cases hj : j.1 % 2 = 0
      · rw [ite_eq_left hj]; exact ite_eq_left ⟨(X.mem_arm_ce θ).2 rfl, hj⟩
      · rw [ite_eq_right hj]; exact ite_eq_right fun h => hj h.2
    exact ⟨(h4 _).trans (ite_eq_left (show (0 : ℕ) % 2 = 0 by decide)), (h4 _).trans (ite_eq_right (show ¬ (1 : ℕ) % 2 = 0 by decide)), (h4 _).trans (ite_eq_left (show (2 : ℕ) % 2 = 0 by decide)),
      (h4 _).trans (ite_eq_right (show ¬ (3 : ℕ) % 2 = 0 by decide))⟩

end Star

end Paper11
