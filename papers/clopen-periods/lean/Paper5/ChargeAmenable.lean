import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Lp.lpSpace
import Paper5.ChargeAuxiliary

/-!
# An invariant compact convex family for an amenable action (§4.3)

Use the definition from §2 with the norm topology of ℓ¹. Keep countably many
approximately equivariant maps, including all their translates. The closed
convex hull of the resulting compact range still consists of probabilities
satisfying the same weak bounds.
-/

noncomputable section
namespace Paper5

open TopologicalSpace

abbrev LOne (Γ : Type*) := lp (fun _ : Γ => ℝ) 1

namespace LOne

variable {Γ : Type*}

def IsProb (x : LOne Γ) := (∀ i, 0 ≤ x i) ∧ ‖x‖ = 1

theorem continuous_eval (g : Γ) : Continuous (fun x : LOne Γ => x g) :=
  (lp.evalCLM ℝ (fun _ : Γ => ℝ) 1 g).continuous

theorem hasSum_norm (x : LOne Γ) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (by simp) x

theorem prob_iff (x : LOne Γ) : x.IsProb ↔ (∀ i, 0 ≤ x i) ∧ HasSum (fun i => x i) 1 := by
  have hh (hx : ∀ i, 0 ≤ x i) : HasSum (fun i => x i) ‖x‖ := by
    simpa only [Real.norm_of_nonneg (hx _)] using hasSum_norm x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, he ▸ hh hx⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, (hh hx).unique he⟩

theorem closed_prob : IsClosed {x : LOne Γ | x.IsProb} := by
  simp only [IsProb, Set.ofPred_and]
  apply IsClosed.inter _ (isClosed_eq continuous_norm continuous_const)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_eval i)

theorem convex_prob : Convex ℝ {x : LOne Γ | x.IsProb} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx, sx⟩ := (prob_iff _).mp hx
  obtain ⟨hy, sy⟩ := (prob_iff _).mp hy
  apply (prob_iff _).mpr
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩
  have h := (sx.mul_left a).add (sy.mul_left b)
  rw [mul_one, mul_one, hab] at h
  exact h

variable [Group Γ]

def moveLinear (g : Γ) : LOne Γ →ₗ[ℝ] LOne Γ where
  toFun x := ⟨fun i => x (g⁻¹ * i), by
    apply (memℓp_gen_iff (by simp)).mpr
    exact (Equiv.mulLeft g⁻¹).summable_iff.mpr
      ((memℓp_gen_iff (by simp)).mp x.memℓp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def move (g : Γ) : LOne Γ →L[ℝ] LOne Γ :=
  (moveLinear g).mkContinuous 1 fun x => by
    rw [one_mul]
    exact le_of_eq ((hasSum_norm (moveLinear g x)).unique
      ((Equiv.mulLeft g⁻¹).hasSum_iff.mpr (hasSum_norm x)))

theorem move_apply (g : Γ) (x : LOne Γ) (i : Γ) : move g x i = x (g⁻¹ * i) := rfl

end LOne

/-- Approximate equivariance in the norm topology of ℓ¹, as in §2. -/
def TopologicallyAmenable (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X] :=
  ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
    ∃ a : C(X, LOne Γ), (∀ x, (a x).IsProb) ∧
      ∀ g ∈ F, ∀ x, ‖a (g • x) - LOne.move g (a x)‖ < ε

def ExactGroup (Γ : Type*) [Group Γ] :=
  ∃ (X : Type*) (_ : TopologicalSpace X) (_ : Nonempty X) (_ : CompactSpace X)
    (_ : MetrizableSpace X) (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
    TopologicallyAmenable Γ X

variable {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Γ X] [MulAction Γ Y]

theorem TopologicallyAmenable.lift (h : TopologicallyAmenable Γ Y)
    (p : C(X, Y)) (hp : ∀ (g : Γ) x, p (g • x) = g • p x) : TopologicallyAmenable Γ X := by
  intro F ε hε
  obtain ⟨a, ha, hb⟩ := h F ε hε
  refine ⟨a.comp p, fun x => ha _, fun g hg x => ?_⟩
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hp]
  exact hb g hg _

namespace AmenableModel

abbrev Index (Γ : Type*) := Finset Γ × ℕ
abbrev Arrays (Γ : Type*) := Γ × Index Γ → LOne Γ

def shift (g : Γ) (x : Arrays Γ) : Arrays Γ := fun i => x (g * i.1, i.2)

def bound (i : Index Γ) := 1 / (i.2 + 1 : ℝ)

def admissible (x : Arrays Γ) :=
  (∀ i, (x i).IsProb) ∧ ∀ i : Index Γ, ∀ g ∈ i.1,
    ‖x (g⁻¹, i) - LOne.move g (x (1, i))‖ ≤ bound i

theorem closed_admissible : IsClosed {x : Arrays Γ | admissible x} := by
  simp only [admissible, Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => (LOne.closed_prob (Γ := Γ)).preimage (show Continuous (fun x : Arrays Γ => x i) from continuous_apply i)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const

theorem convex_admissible : Convex ℝ {x : Arrays Γ | admissible x} := by
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ a b ha hb hab
  refine ⟨fun i => LOne.convex_prob (hx i) (hy i) ha hb hab, ?_⟩
  intro i g hg
  let w := fun z : Arrays Γ => z (g⁻¹, i) - LOne.move g (z (1, i))
  have he : w (a • x + b • y) = a • w x + b • w y := by
    simp only [w, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  change ‖w _‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ex i g hg) ha)
    (mul_le_mul_of_nonneg_left (ey i g hg) hb)).trans ?_
  rw [← add_mul, hab, one_mul]

def orbit (a : Index Γ → C(X, LOne Γ)) (y : X) : Arrays Γ :=
  fun i => a i.2 (i.1⁻¹ • y)

def hull (a : Index Γ → C(X, LOne Γ)) := closure (convexHull ℝ (Set.range (orbit a)))

theorem exists_family [ContinuousConstSMul Γ X] [CompactSpace X] [Nonempty X]
    (h : TopologicallyAmenable Γ X) :
    ∃ K : Set (Arrays Γ), K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ g x, x ∈ K → shift g x ∈ K) ∧ (∀ x ∈ K, admissible x) := by
  choose a ha hb using fun i : Index Γ => h i.1 (bound i) (by unfold bound; positivity)
  have hi : Set.range (orbit a) ⊆ hull a :=
    (subset_convexHull ℝ _).trans subset_closure
  refine ⟨hull a, (Set.range_nonempty _).mono hi, ?_, (convex_convexHull ℝ _).closure, ?_, ?_⟩
  · have hc : Continuous (orbit a) := continuous_pi fun i =>
      (a i.2).continuous.comp (continuous_const_smul _)
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(isCompact_range hc).totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
  · intro g
    change hull a ⊆ shift g ⁻¹' hull a
    have hc : Continuous (shift g) := continuous_pi fun i => continuous_apply _
    apply closure_minimal _ (isClosed_closure.preimage hc)
    apply convexHull_min
    · rintro _ ⟨y, rfl⟩
      apply hi
      exact ⟨g⁻¹ • y, by ext i : 1; simp [shift, orbit, mul_smul]⟩
    · exact fun _ hx _ hy _ _ hu hv huv => (convex_convexHull ℝ _).closure hx hy hu hv huv
  · change hull a ⊆ {x | admissible x}
    apply closure_minimal _ closed_admissible
    apply convexHull_min _ convex_admissible
    rintro _ ⟨y, rfl⟩
    refine ⟨fun i => ha _ _, fun i g hg => ?_⟩
    simpa [orbit] using (hb i g hg y).le

end AmenableModel
end Paper5
