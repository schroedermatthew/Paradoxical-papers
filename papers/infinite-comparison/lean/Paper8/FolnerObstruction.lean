import Paper8.FiberSeparation
import Paper8.LabelsExpansion

/-! §1.1. An action of a group satisfying the left Følner criterion
on a nonempty compact metrizable space has an invariant probability.
The separation argument from §8.6 works without any dimension
assumption. Its positive sum of differences cannot have small
averages over the finite pieces of an orbit. -/

open Finset
open scoped Classical Pointwise
namespace Paper8
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [MulAction G X]

/-- The orbit is indexed by the group elements of E. Repeated orbit
points are counted with multiplicity, so no freeness is needed. -/
private lemma orbit_sum_bound (x : X) (f : C(X,ℝ)) {E F : Finset G}
    (sub : E ⊆ F) :
    |(∑ s ∈ F, f (s • x)) - ∑ s ∈ E, f (s • x)| ≤
      ((F.card : ℝ) - E.card) * ‖f‖ := by
  rw [← sum_sdiff_eq_sub sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ F \ E, ‖f‖ := sum_le_sum fun s _ => by
      rw [← Real.norm_eq_abs]
      exact f.norm_coe_le_norm _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]

/-- Both E and the translated copy lie in F and have the same size.
Only the two complements in F can affect the sum of a coboundary. -/
private lemma difference_sum_bound (x : X) (f : C(X,ℝ)) {E F : Finset G}
    (sub : E ⊆ F) {g : G} (hit : ∀ s ∈ E, g * s ∈ F) :
    ∑ s ∈ E, (f (s • x) - f (g • s • x)) ≤
      ((F.card : ℝ) - E.card) * (2 * ‖f‖) := by
  have inj := mul_right_injective g
  have h₁ := orbit_sum_bound x f sub
  have h₂ := orbit_sum_bound x f (image_subset_iff.mpr hit)
  rw [sum_image inj.injOn,card_image_of_injective _ inj] at h₂
  simp only [mul_smul] at h₂
  rw [sum_sub_distrib]
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

variable [Nonempty X] [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

/-- §1.1. Absence of an invariant Borel probability on a nonempty
compact space forces failure of the left Følner criterion. -/
theorem not_leftFolner_of_noInvariant (hn : NoInvariantProbability G X) : ¬ LeftFolner G := by
  intro folner
  obtain ⟨w,hw,pos⟩ := Fiber.positive_difference hn
  obtain ⟨n,c,u,e⟩ := Submodule.mem_span_set'.mp hw
  have diff (i : Fin n) : ∃ g : G, ∃ f : C(X,ℝ), (u i).val = f - Fiber.shifted g f :=
    (u i).property
  choose g f hf using diff
  let v (i : Fin n) := c i • f i
  have iden (x : X) : w x = ∑ i, (v i x - v i ((g i)⁻¹ • x)) := by
    rw [← e,sum_apply]
    apply sum_congr rfl
    intro i _
    rw [hf i]
    exact mul_sub (c i) (f i x) (f i ((g i)⁻¹ • x))
  let T := insert (1 : G) (univ.image fun i => (g i)⁻¹)
  let M := ∑ i, 2 * ‖v i‖
  have hm : 0 < M + 1 := by unfold M; positivity
  let δ := (1 / 2 : ℝ) / (M + 1)
  obtain ⟨E,ne,small⟩ := folner T (mem_insert_self _ _) δ (by unfold δ; positivity)
  let F := T * E
  have sub : E ⊆ F := fun s hs =>
    mem_mul.mpr ⟨1,mem_insert_self _ _,s,hs,one_mul _⟩
  have hit (i : Fin n) (s : G) (hs : s ∈ E) : (g i)⁻¹ * s ∈ F :=
    mem_mul.mpr ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)),s,hs,rfl⟩
  let x := Classical.arbitrary X
  have high : (E.card : ℝ) * (1/2) < ∑ s ∈ E, w (s • x) := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_lt_sum_of_nonempty ne (fun s _ => pos (s • x))
  have low : ∑ s ∈ E, w (s • x) ≤ ((F.card : ℝ) - E.card) * M := by
    simp_rw [iden]
    rw [sum_comm]
    unfold M
    rw [mul_sum]
    exact sum_le_sum fun i _ => difference_sum_bound x (v i) sub (hit i)
  have nonneg : 0 ≤ (F.card : ℝ) - E.card :=
    sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card sub))
  have tiny : (F.card : ℝ) - E.card < E.card * δ := by
    change (F.card : ℝ) < (1+δ)*E.card at small
    linarith only [small]
  have step := mul_lt_mul_of_pos_right tiny hm
  rw [mul_assoc,show δ * (M + 1) = 1/2 from div_mul_cancel₀ _ hm.ne'] at step
  exact (high.trans_le low).not_ge
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) nonneg).trans step.le)

end Paper8
