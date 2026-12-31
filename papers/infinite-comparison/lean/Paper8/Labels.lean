import Mathlib.Dynamics.Minimal
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Paper8.LabelsHall

/-! §9, Theorem C. Expansion and Hall's theorem remove all repetitions
as soon as a uniform finite bound holds on arbitrarily small targets. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

/-- The explicit orbit-hitting hypothesis used throughout the proof is
equivalent to minimality in Mathlib. -/
theorem minimal_iff_hits (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] :
    MulAction.IsMinimal G X ↔
      ∀ (x : X) (V : Set X), IsOpen V → V.Nonempty → ∃ g : G, g • x ∈ V := by
  constructor
  · intro h x V ho hn
    obtain ⟨_,⟨g,rfl⟩,hg⟩ := (MulAction.dense_orbit G x).exists_mem_open ho hn
    exact ⟨g,hg⟩
  · intro h
    constructor
    intro x
    apply dense_iff_inter_open.mpr
    intro V ho hn
    obtain ⟨g,hg⟩ := h x V ho hn
    exact ⟨g • x,hg,⟨g,rfl⟩⟩

variable {G Q X : Type} [Group G] [Group Q] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    (π : G →* Q) (hsurj : Function.Surjective π)

include hsurj in
/-- Take a Lebesgue number for the common refinement of all the lifted
covers. A member is indexed by one choice of correction for each lift.
Thus uniform smallness in the original metric suffices for every lift. -/
theorem correct_lifts {D : Finset G} {V : Set X} (hd : ReturnCover D V)
    (hv : IsOpen V) (A : Finset Q) :
    ∃ η : ℝ, 0 < η ∧ ∀ U : Set X, U.Nonempty → Metric.diam U < η →
    ∃ p : A → G, (∀ a : A, ∃ d ∈ D, π (p a) = π d * a.val) ∧
      ∀ a : A, ∀ x ∈ U, p a • x ∈ V := by
  choose lift hlift using fun a : A => hsurj a.val
  let move (d : A → D) (a : A) := (d a).val * lift a
  let W (d : A → D) := ⋂ a : A, (fun x : X => move d a • x) ⁻¹' V
  have ho (d : A → D) : IsOpen (W d) :=
    isOpen_iInter_of_finite fun _ => hv.preimage (continuous_const_smul _)
  have hc : Set.univ ⊆ ⋃ d, W d := by
    intro x _
    choose c hD he using fun a : A => hd (lift a • x)
    let d (a : A) : D := ⟨c a,hD a⟩
    refine Set.mem_iUnion.mpr ⟨d, Set.mem_iInter.mpr ?_⟩
    intro a
    change (c a * lift a) • x ∈ V
    rw [mul_smul]
    exact he a
  obtain ⟨η,hη,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨η,hη,?_⟩
  rintro U ⟨y,hy⟩ hdiam
  obtain ⟨d,h⟩ := hball y (Set.mem_univ y)
  refine ⟨move d, fun a => ⟨(d a).val,(d a).property,?_⟩, ?_⟩
  · unfold move
    rw [map_mul, hlift]
  · intro a x hx
    have hxy : x ∈ Metric.ball y η := Metric.mem_ball.mpr
      ((Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx hy).trans_lt hdiam)
    exact Set.mem_iInter.mp (h hxy) a

variable (hex : Expansion Q) (hna : ¬ LeftFolner Q)
    (hmin : ∀ (x : X) (V : Set X), IsOpen V → V.Nonempty → ∃ g : G, g • x ∈ V)

include hsurj hmin

include hex in
/-- A single scale suffices for each desired open target and bound r.
The centre of the small set can be anywhere. -/
theorem remove_repetitions (r : ℕ) {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ η : ℝ, 0 < η ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
      Metric.diam U < η → mπ π U ≤ r → mπ π V = 1 := by
  let : Nonempty X := hne.to_type
  obtain ⟨D,hd⟩ := exists_return_cover hmin hv hne
  obtain ⟨A,ha⟩ := hex (r * D.card)
  obtain ⟨η,hη,corr⟩ := correct_lifts π hsurj hd hv A
  refine ⟨η,hη,?_⟩
  intro U hu hnu hdiam hsmall
  obtain ⟨p,hp,ht⟩ := corr U hnu hdiam
  obtain ⟨F,hc,hf⟩ := mπ_attained π hmin hu hnu
  apply (mπ_one_iff π hmin hv hne).mpr
  exact relabel π hc hd.nonempty ha p hp ht (hf.le.trans hsmall)

include hex in
theorem theoremC_of_expansion :
    (∀ V : Set X, IsOpen V → V.Nonempty → mπ π V = 1) ∨
    (∀ r : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
      Metric.diam U < η → r < mπ π U) := by
  by_cases h : ∀ V : Set X, IsOpen V → V.Nonempty → mπ π V = 1
  · exact Or.inl h
  push Not at h
  obtain ⟨V,hv,hne,hbad⟩ := h
  right
  intro r
  obtain ⟨η,hη,h⟩ := remove_repetitions π hsurj hex hmin r hv hne
  exact ⟨η,hη,fun U hu hnu hdiam => lt_of_not_ge (fun he => hbad (h U hu hnu hdiam he))⟩

include hna in
/-- Theorem C, dichotomy. Nonamenability is stated exactly as the
failure of the left Følner criterion from §9.1. -/
theorem theoremC_dichotomy :
    (∀ V : Set X, IsOpen V → V.Nonempty → mπ π V = 1) ∨
    (∀ r : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
      Metric.diam U < η → r < mπ π U) :=
  theoremC_of_expansion π hsurj (expansion_of_not_leftFolner Q hna) hmin

include hna in
/-- On a nonempty space the two alternatives are exclusive. In particular
uniform divergence is equivalent to a metric-independent condition. -/
theorem theoremC_exclusive [Nonempty X] :
    (∀ r : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
      Metric.diam U < η → r < mπ π U) ↔
    ¬ (∀ V : Set X, IsOpen V → V.Nonempty → mπ π V = 1) := by
  constructor
  · intro h hone
    obtain ⟨η,hη,lim⟩ := h 1
    obtain ⟨x⟩ := ‹Nonempty X›
    have hpos : 0 < η/3 := by positivity
    have hne : (Metric.ball x (η/3)).Nonempty := Metric.nonempty_ball.mpr hpos
    have hsmall : Metric.diam (Metric.ball x (η/3)) < η :=
      (Metric.diam_ball hpos.le).trans_lt (by linarith)
    exact (lim _ Metric.isOpen_ball hne hsmall).ne (hone _ Metric.isOpen_ball hne).symm
  · exact (theoremC_dichotomy π hsurj hna hmin).resolve_left

end Paper8
