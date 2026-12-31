import Paper4.Lemma10
import Paper4.LettersFour
import Paper4.MotionMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Paper 4: Lemma 11 and statement (86) (Sections 8.7 and 11.5)

We choose a rotation for each letter, written as a matrix, and one or several vectors. The choices for which the images of the
vectors under given words are linearly independent form a dense open set. That the set is dense was proved in
`Paper4/FourPosition.lean` and `Paper4/GeneralPosition.lean` for rotations given by quaternions.
-/

namespace Paper4

open Quaternion Matrix Filter Topology
open scoped Classical RealInnerProductSpace

section Matrices

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem matrixOf_mulVec (V : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (x : 𝔼) : matrixOf V *ᵥ x.ofLp = (V x).ofLp := by
  ext i
  rw [apply_eq_sum]
  rfl

theorem matrixOf_mem {V : 𝔼 ≃ₗᵢ[ℝ] 𝔼} (h : detOf V = 1) : matrixOf V ∈ specialOrthogonalGroup (Fin n) ℝ :=
  mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' (Fin n) ℝ).2 (transpose_mul_matrixOf V), (det_matrixOf V).trans h⟩

/-- Every matrix in `SO(n)` is the matrix of a rotation. -/
theorem exists_matrixOf (M : specialOrthogonalGroup (Fin n) ℝ) : ∃ V : 𝔼 ≃ₗᵢ[ℝ] 𝔼, matrixOf V = M.1 ∧ detOf V = 1 := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 M.2
  let U : unitary (𝔼 →L[ℝ] 𝔼) := ⟨toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M.1, Unitary.map_mem (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) h1⟩
  have h3 : matrixOf (Unitary.linearIsometryEquiv U) = M.1 := by
    ext i j
    rw [matrixOf, Matrix.of_apply]
    change (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M.1 (EuclideanSpace.single j 1)).ofLp i = _
    rw [ofLp_toEuclideanCLM]
    simp
  exact ⟨_, h3, by rw [← det_matrixOf, h3, h2]⟩

variable {A : Type*}

/-- Words of matrices and words of rotations. -/
theorem lift_mulVec {M : A → specialOrthogonalGroup (Fin n) ℝ} {V : A → 𝔼 ≃ₗᵢ[ℝ] 𝔼} (h : ∀ a, matrixOf (V a) = (M a).1)
    (g : FreeGroup A) : ∀ x : 𝔼, (FreeGroup.lift M g).1 *ᵥ x.ofLp = (FreeGroup.lift V g x).ofLp := by
  induction g using FreeGroup.induction_on with
  | one =>
    intro x
    rw [_root_.map_one, _root_.map_one]
    exact one_mulVec _
  | of a =>
    intro x
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, ← h a]
    exact matrixOf_mulVec _ _
  | inv_of a _ =>
    intro x
    rw [_root_.map_inv, _root_.map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    obtain ⟨y, rfl⟩ := (V a).surjective x
    rw [← matrixOf_mulVec, h a, mulVec_mulVec, show ((M a)⁻¹).1 * (M a).1 = 1 from congrArg Subtype.val (inv_mul_cancel (M a)), one_mulVec]
    exact congrArg _ ((V a).symm_apply_apply y).symm
  | mul g g' h1 h2 =>
    intro x
    rw [_root_.map_mul, _root_.map_mul]
    change ((FreeGroup.lift M g).1 * (FreeGroup.lift M g').1) *ᵥ x.ofLp = (FreeGroup.lift V g (FreeGroup.lift V g' x)).ofLp
    rw [← mulVec_mulVec, h2, h1]

/-- Words of matrices depend continuously on the letters. -/
theorem continuous_lift_matrix (g : FreeGroup A) :
    Continuous fun M : A → specialOrthogonalGroup (Fin n) ℝ => (FreeGroup.lift M g).1 := by
  induction g using FreeGroup.induction_on with
  | one => simpa using (continuous_const : Continuous fun _ : A → specialOrthogonalGroup (Fin n) ℝ => (1 : Matrix (Fin n) (Fin n) ℝ))
  | of a =>
    simp only [FreeGroup.lift_apply_of]
    exact continuous_subtype_val.comp (continuous_apply a)
  | inv_of a _ =>
    simp only [_root_.map_inv, FreeGroup.lift_apply_of]
    exact (continuous_subtype_val.comp (continuous_apply a)).star
  | mul g g' h1 h2 =>
    simp only [_root_.map_mul]
    exact h1.mul h2

/-- `n` vectors are independent if only zero is perpendicular to all of them. The vectors here are images under words. -/
theorem linearIndependent_words {V : A → 𝔼 ≃ₗᵢ[ℝ] 𝔼} {g : Fin n → FreeGroup A} {e : Fin n → 𝔼}
    (h : ∀ z : 𝔼, (∀ i, ⟪FreeGroup.lift V (g i)⁻¹ z, e i⟫ = 0) → z = 0) :
    LinearIndependent ℝ fun i => (FreeGroup.lift V (g i) (e i)).ofLp := by
  have h4 : LinearIndependent ℝ fun i => FreeGroup.lift V (g i) (e i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (Eq.le (Eq.symm ?_)) (by simp)
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro z hz
    refine (Submodule.mem_bot ℝ).2 (h z fun i => ?_)
    have h5 := (Submodule.mem_orthogonal' _ _).1 hz _ (Submodule.subset_span ⟨i, rfl⟩)
    have h6 : FreeGroup.lift V (g i)⁻¹ (FreeGroup.lift V (g i) (e i)) = e i := by
      change (FreeGroup.lift V (g i)⁻¹ * FreeGroup.lift V (g i)) (e i) = e i
      rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
      rfl
    rw [← h5, ← LinearIsometryEquiv.inner_map_map (FreeGroup.lift V (g i)⁻¹) z, h6]
  exact h4.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)

theorem tendsto_of_norm_sub_lt {F : Type*} [NormedAddCommGroup F] {u : ℕ → F} {v : F} (h : ∀ k : ℕ, ‖u k - v‖ < 1 / ((k : ℝ) + 1)) :
    Tendsto u atTop (𝓝 v) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (h k).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-- The matrices converge if the images of the unit vectors do. -/
theorem tendsto_matrixOf {V : ℕ → 𝔼 ≃ₗᵢ[ℝ] 𝔼} {V₀ : 𝔼 ≃ₗᵢ[ℝ] 𝔼} (h : ∀ x, Tendsto (fun k => V k x) atTop (𝓝 (V₀ x))) :
    Tendsto (fun k => matrixOf (V k)) atTop (𝓝 (matrixOf V₀)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [matrixOf, Matrix.of_apply]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (h (EuclideanSpace.single j 1))

end Matrices

variable {A : Type*} [Fintype A]

/-- **Lemma 11 (general position in four dimensions).** Choose a rotation in `SO(4)` for each of finitely many letters, and a vector
`e`. Let `Q` be a finite set of quadruples of distinct elements of the free group on these letters. The choices for which the four
images of `e` under each quadruple are linearly independent form a dense open set. -/
theorem lemma11 {Q : Set (Fin 4 → FreeGroup A)} (hQ : Q.Finite) (hinj : ∀ w ∈ Q, Function.Injective w) :
    IsOpen {x : (A → specialOrthogonalGroup (Fin 4) ℝ) × (Fin 4 → ℝ) |
        ∀ w ∈ Q, LinearIndependent ℝ fun i => (FreeGroup.lift x.1 (w i)).1 *ᵥ x.2} ∧
      Dense {x : (A → specialOrthogonalGroup (Fin 4) ℝ) × (Fin 4 → ℝ) |
        ∀ w ∈ Q, LinearIndependent ℝ fun i => (FreeGroup.lift x.1 (w i)).1 *ᵥ x.2} := by
  constructor
  · rw [show {x : (A → specialOrthogonalGroup (Fin 4) ℝ) × (Fin 4 → ℝ) |
        ∀ w ∈ Q, LinearIndependent ℝ fun i => (FreeGroup.lift x.1 (w i)).1 *ᵥ x.2} =
      ⋂ w ∈ Q, {x | LinearIndependent ℝ fun i => (FreeGroup.lift x.1 (w i)).1 *ᵥ x.2} by ext x; simp]
    refine hQ.isOpen_biInter fun w _ => ?_
    refine isOpen_setOf_linearIndependent.preimage (continuous_pi fun i => ?_)
    exact ((continuous_lift_matrix (w i)).comp continuous_fst).matrix_mulVec continuous_snd
  · intro x₀
    -- the given rotations come from quaternions
    choose V₀ hV₀ hdet₀ using fun a => exists_matrixOf (x₀.1 a)
    have h1 : ∀ a, ∃ p : ℍ[ℝ] × ℍ[ℝ], (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ V₀ a = rot4 p := by
      intro a
      obtain ⟨u, v, hu, hv, h⟩ := exists_two4Hom (hdet₀ a)
      exact ⟨(u * u, v * v), ⟨mul_ne_zero hu hu, mul_ne_zero hv hv⟩, by rw [rot4_mul_self hu hv, h]⟩
    choose p₀ hp₀ hVp₀ using h1
    have hdet : ∀ p : ℍ[ℝ] × ℍ[ℝ], p.1 ≠ 0 → p.2 ≠ 0 → detOf (rot4 p) = 1 := by
      intro p h1 h2
      obtain ⟨u, hu⟩ := exists_mul_self p.1
      obtain ⟨v, hv⟩ := exists_mul_self p.2
      have hu0 : u ≠ 0 := fun h => h1 (by rw [← hu, h, mul_zero])
      have hv0 : v ≠ 0 := fun h => h2 (by rw [← hv, h, mul_zero])
      rw [show p = (u * u, v * v) from Prod.ext hu.symm hv.symm, rot4_mul_self hu0 hv0, detOf_sq hu0 hv0]
    -- nearby quaternions in general position
    let G : Set (FreeGroup A) := ⋃ w ∈ Q, Set.range fun i => (w i)⁻¹
    have hG : G.Finite := hQ.biUnion fun w _ => Set.finite_range _
    choose p E hp hnear hE hgen using fun k : ℕ =>
      exists_fourGeneral p₀ hp₀ (WithLp.toLp 2 x₀.2) (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat hG
    let x : ℕ → (A → specialOrthogonalGroup (Fin 4) ℝ) × (Fin 4 → ℝ) := fun k =>
      (fun a => ⟨matrixOf (rot4 (p k a)), matrixOf_mem (hdet _ (hp k a).1 (hp k a).2)⟩, (E k).ofLp)
    refine mem_closure_of_tendsto (f := x) (b := atTop) ?_ (Eventually.of_forall fun k w hw => ?_)
    · refine Prod.tendsto_iff _ _ |>.2 ⟨tendsto_pi_nhds.2 fun a => tendsto_subtype_rng.2 ?_,
        ((PiLp.continuous_ofLp 2 _).tendsto _).comp (tendsto_of_norm_sub_lt hE)⟩
      rw [← hV₀ a, hVp₀ a]
      exact tendsto_matrixOf (tendsto_rot4 (hp₀ a).1 (hp₀ a).2 (Prod.tendsto_iff _ _ |>.2
        ⟨tendsto_of_norm_sub_lt fun k => (hnear k a).1, tendsto_of_norm_sub_lt fun k => (hnear k a).2⟩))
    · -- the images are linearly independent
      have h3 : ∀ i, (FreeGroup.lift (x k).1 (w i)).1 *ᵥ (x k).2 = (FreeGroup.lift (fun a => rot4 (p k a)) (w i) (E k)).ofLp :=
        fun i => lift_mulVec (fun a => rfl) (w i) (E k)
      change LinearIndependent ℝ fun i => (FreeGroup.lift (x k).1 (w i)).1 *ᵥ (x k).2
      simp only [h3]
      exact linearIndependent_words fun z hz => hgen k (fun i => (w i)⁻¹) (fun i j h => hinj w hw (inv_injective h))
        (fun i => Set.mem_biUnion hw ⟨i, rfl⟩) z hz

/-- **Statement (86).** Choose a rotation of space for each of finitely many letters, and finitely many vectors `e i`. Let `Q` be a
finite set of triples of different pairs `(g, i)` of a word and an index. The choices for which the three vectors `g e i` of each
triple are linearly independent form a dense open set. -/
theorem general_position_dense_open {I : Type*} [Fintype I] {Q : Set (Fin 3 → FreeGroup A × I)} (hQ : Q.Finite)
    (hinj : ∀ w ∈ Q, Function.Injective w) :
    IsOpen {x : (A → specialOrthogonalGroup (Fin 3) ℝ) × (I → Fin 3 → ℝ) |
        ∀ w ∈ Q, LinearIndependent ℝ fun a => (FreeGroup.lift x.1 (w a).1).1 *ᵥ x.2 (w a).2} ∧
      Dense {x : (A → specialOrthogonalGroup (Fin 3) ℝ) × (I → Fin 3 → ℝ) |
        ∀ w ∈ Q, LinearIndependent ℝ fun a => (FreeGroup.lift x.1 (w a).1).1 *ᵥ x.2 (w a).2} := by
  constructor
  · rw [show {x : (A → specialOrthogonalGroup (Fin 3) ℝ) × (I → Fin 3 → ℝ) |
        ∀ w ∈ Q, LinearIndependent ℝ fun a => (FreeGroup.lift x.1 (w a).1).1 *ᵥ x.2 (w a).2} =
      ⋂ w ∈ Q, {x | LinearIndependent ℝ fun a => (FreeGroup.lift x.1 (w a).1).1 *ᵥ x.2 (w a).2} by ext x; simp]
    refine hQ.isOpen_biInter fun w _ => ?_
    refine isOpen_setOf_linearIndependent.preimage (continuous_pi fun a => ?_)
    exact ((continuous_lift_matrix (w a).1).comp continuous_fst).matrix_mulVec ((continuous_apply (w a).2).comp continuous_snd)
  · intro x₀
    choose V₀ hV₀ hdet₀ using fun a => exists_matrixOf (x₀.1 a)
    choose q₀ hq₀ hVq₀ using fun a => exists_rotQ (hdet₀ a)
    let G : Set (FreeGroup A) := ⋃ w ∈ Q, Set.range fun a => (w a).1⁻¹
    have hG : G.Finite := hQ.biUnion fun w _ => Set.finite_range _
    choose q E hq hE hgen using fun k : ℕ =>
      general_position q₀ hq₀ (fun i => WithLp.toLp 2 (x₀.2 i)) (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat hG
    let x : ℕ → (A → specialOrthogonalGroup (Fin 3) ℝ) × (I → Fin 3 → ℝ) := fun k =>
      (fun a => ⟨matrixOf (rotQ (q k a)), matrixOf_mem (detOf_rotQ _)⟩, fun i => (E k i).ofLp)
    refine mem_closure_of_tendsto (f := x) (b := atTop) ?_ (Eventually.of_forall fun k w hw => ?_)
    · refine Prod.tendsto_iff _ _ |>.2 ⟨tendsto_pi_nhds.2 fun a => tendsto_subtype_rng.2 ?_, tendsto_pi_nhds.2 fun i =>
        ((PiLp.continuous_ofLp 2 _).tendsto _).comp (tendsto_of_norm_sub_lt fun k => hE k i)⟩
      rw [← hV₀ a, hVq₀ a]
      exact tendsto_matrixOf (tendsto_rotQ (hq₀ a) (tendsto_of_norm_sub_lt fun k => (hq k a).2))
    · have h3 : ∀ a, (FreeGroup.lift (x k).1 (w a).1).1 *ᵥ (x k).2 (w a).2 =
          (FreeGroup.lift (fun a => rotQ (q k a)) (w a).1 (E k (w a).2)).ofLp := fun a => lift_mulVec (fun a => rfl) (w a).1 (E k (w a).2)
      change LinearIndependent ℝ fun a => (FreeGroup.lift (x k).1 (w a).1).1 *ᵥ (x k).2 (w a).2
      simp only [h3]
      refine linearIndependent_words fun z hz => hgen k (fun a => (w a).1⁻¹) (fun a => (w a).2) (fun a b h => hinj w hw ?_)
        (fun a => Set.mem_biUnion hw ⟨a, rfl⟩) z hz
      exact Prod.ext (inv_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

end Paper4
