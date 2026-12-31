import Paper6.InsertActualInstall
import Paper6.MarkActualPartialI

/-! # §7.1. Equation (18) for every Case I input

This applies unchanged to a discrete orbit for a finite stage and to
the marked base at the limit. The canonical output sets the reserved
bits to zero. Changing a bit at an exterior vertex gives another row
over the same marked base.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes PartialI

variable {Γ B X : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv)) [ContinuousConstSMul Γ B] (C : ℕ → ℕ)
  {k h q : ℕ} {big : 6 < m-ℓ}
  {room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h}
  {J : ℕ → Shape Γ} {E : ℕ → Set B}
  {ws : ℕ → (A.rulesI hs H inc stay C).space} {t : ℕ → Test Γ B}
  [TopologicalSpace X] [MulAction Γ X]
  (u : Input (A.setupI hs H inc stay D C big room) J E ws t X)
  (cap : k+1 ≤ C k) (large : q+1+h+ℓ+2 ≤ m-ℓ-h)

local notation "pr" => A.partialI hs H inc stay D C u k
local notation "prx" => prescription u.eqv pr cap large

theorem solvesI {x : X} {a : Γ → Fin m → ℤ} (ha : (prx).Solves x a) :
    u.Solves k x (filled ha) := by
  refine ⟨legal_filled ha,?_⟩
  rintro v (s|i) e
  · rfl
  apply Subtype.ext
  rw [filled_arrow]
  apply kept ha
  exact e.imp ((u.sites _ _ _).mpr) ((u.sites _ _ _).mpr)

variable [MeasurableSpace X] [BorelSpace X]

theorem filled_measurable {a : X → Γ → Fin m → ℤ}
    (ha : ∀ x, (prx).Solves x (a x)) (ma : Measurable a) (v : Γ) :
    Measurable (fun x => filled (ha x) v) := by
  apply Measurable.of_eval
  rintro (s|i)
  · exact u.pre_meas (A.transportI hs H inc stay D C big room) k v (.inl s)
  apply Measurable.subtype_mk
  exact (measurable_pi_apply i).comp ((measurable_pi_apply v).comp ma)

omit [MeasurableSpace X] [BorelSpace X] in
theorem filled_shift {a : X → Γ → Fin m → ℤ}
    (ha : ∀ x, (prx).Solves x (a x))
    (eq : ∀ x g v i, a (g • x) (g*v) i = a x v i) (g : Γ) (x : X) :
    filled (ha (g • x)) = g • filled (ha x) := by
  funext v s
  change filled _ v s = filled _ (g⁻¹*v) s
  rcases s with s|i
  · change u.pre k (g • x) v (.inl s) = u.pre k x (g⁻¹*v) (.inl s)
    simpa using u.pre_shift k g x (g⁻¹*v) (.inl s)
  apply Subtype.ext
  rw [filled_arrow,filled_arrow]
  simpa using eq x g (g⁻¹*v) i

/-- Canonical Borel solutions and independent variation of the reserved
slot in Case I, with all witness and edge-count hypotheses discharged. -/
theorem solutionsI [ContinuousConstSMul Γ X] (hf : Paper1.IsFreeAction Γ X)
    (cap : k+1 ≤ C k) (large : q+1+h+ℓ+2 ≤ m-ℓ-h) :
    u.Solutions k := by
  have meas := A.partialI_measurable hs H inc stay D C u k
  let F := prescription u.eqv pr cap large
  obtain ⟨a,ma,eq,ha,zero⟩ := F.equation18 (u.open_region k).measurableSet
    (residual_measurable u.eqv pr cap large meas)
    (initial_measurable u.eqv pr cap large meas)
  refine ⟨⟨fun x => filled (ha x),fun x => A.solvesI hs H inc stay D C u cap large (ha x),
    A.filled_measurable hs H inc stay D C u cap large ha ma,
    A.filled_shift hs H inc stay D C u cap large ha eq⟩,?_⟩
  intro x hx
  obtain ⟨b,hb,bits⟩ := F.arbitrary_bits hf x (fun _ => true)
  refine ⟨_,_,A.solvesI hs H inc stay D C u cap large (ha x),
    A.solvesI hs H inc stay D C u cap large hb,?_⟩
  intro same
  have ext : (1 : Γ)⁻¹ • x ∉ u.region k := by simpa
  let R := exterior u.eqv pr cap large
  let i := ((A.pullback u.base u.eqv).available (u.region k) ((1 : Γ)⁻¹ • x)).min'
    (R.nonempty _ ext)
  have ab : a x 1 i = b 1 i := congrArg (fun y : Field S m C k => (y 1 (.inr i)).val) same
  have a0 : a x 1 i = 0 := zero x 1 ext
  have b1 : b 1 i = 1 := bits 1 ext
  omega

end Paper6.Flow.Graph
