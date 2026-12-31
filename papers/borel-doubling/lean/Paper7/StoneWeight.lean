import Paper7.StoneTruncate

/-! # Averaging the forbidden ports

Each anchor forbids at most one port. At least one of the three ports
therefore has weight at most a third. Across a conflict outside the
finite cores, the two forbidden weights sum to more than four fifths.
-/
open Function Set Filter Topology TopologicalSpace Classical
open scoped lp
noncomputable section
namespace Paper7.Stone.Ports
variable {V G : Type} (D : Finset G)
    (p : V → ℓ¹(G, ℝ)) (b : V → G → Option (Fin 3))

def weight (x : V) (i : Fin 3) : ℝ :=
  ∑ g ∈ D, if b x g = some i then p x g else 0

theorem continuous_weight [TopologicalSpace V] (cp : Continuous p) (cb : ∀ g, IsLocallyConstant (fun x => b x g))
    (i : Fin 3) : Continuous (fun x => weight D p b x i) := by
  refine continuous_finsetSum D (fun g _ => continuous_iff_continuousAt.mpr (fun x => ?_))
  have h : Continuous (fun y => if b x g = some i then p y g else 0) := by
    by_cases e : b x g = some i
    · simpa [e] using coordinate cp g
    · simp [e,continuous_const]
  apply h.continuousAt.congr
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (cb g) x] with y hy
  simp [hy]

theorem weight_sum (pos : ∀ x g, 0 ≤ p x g) (mass : ∀ x, HasSum (p x) 1)
    (x : V) : ∑ i, weight D p b x i ≤ 1 := by
  unfold weight
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ g ∈ D, p x g) (Finset.sum_le_sum ?_) ?_
  · intro g _
    cases b x g with
    | none => simpa using pos x g
    | some i => simp
  · exact ((mass x).summable.sum_le_tsum D (fun g _ => pos x g)).trans_eq (mass x).tsum_eq

theorem weight_pair [Group G] (pos : ∀ x g, 0 ≤ p x g)
    (F : Finset G) (sub : F ⊆ D) (x y : V) (i j : Fin 3) (a : G)
    (incl : ∀ g ∈ F, a * g ∈ D)
    (large : 9/10 < ∑ g ∈ F, p x g)
    (close : ‖p y - translate a (p x)‖ < 1/10)
    (cover : ∀ g ∈ F, b x g = some i ∨ b y (a*g) = some j) :
    4/5 < weight D p b x i + weight D p b y j := by
  let err (g : G) : ℝ := |p y g - p x (a⁻¹*g)|
  let w (v : V) (k : Fin 3) (g : G) : ℝ := if b v g = some k then p v g else 0
  have nn (v k g) : 0 ≤ w v k g := by unfold w; split <;> simp [pos]
  have shift (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) : ∑ g ∈ F, f (a*g) ≤ ∑ g ∈ D, f g := by
    have inj : Injective (fun g : G => a * g) := fun _ _ e => mul_left_cancel e
    rw [← Finset.sum_image inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr incl) (fun g _ _ => hf g)
  have he : HasSum err ‖p y - translate a (p x)‖ := error_hasSum a _ _
  have smallError : ∑ g ∈ F, err (a*g) < 1/10 :=
    lt_of_le_of_lt ((shift err (fun _ => abs_nonneg _)).trans
      (((he.summable.sum_le_tsum D (fun _ _ => abs_nonneg _))).trans_eq he.tsum_eq)) close
  have cost : ∑ g ∈ F, p x g ≤
      ∑ g ∈ F, (w x i g + w y j (a*g) + err (a*g)) := by
    refine Finset.sum_le_sum (fun g hg => ?_)
    have h1 := nn x i g
    have h2 := nn y j (a*g)
    have h3 : 0 ≤ err (a*g) := abs_nonneg _
    rcases cover g hg with h|h
    · rw [show w x i g = p x g by simp [w,h]]
      linarith
    · rw [show w y j (a*g) = p y (a*g) by simp [w,h]]
      have d : -(p y (a*g) - p x g) ≤ err (a*g) := by
        simp only [err,inv_mul_cancel_left]
        exact neg_le_abs _
      linarith
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at cost
  have one : ∑ g ∈ F, w x i g ≤ weight D p b x i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => nn x i g)
  have two : ∑ g ∈ F, w y j (a*g) ≤ weight D p b y j := shift _ (nn y j)
  linarith

end Paper7.Stone.Ports
