import Paper1.FixedDistance
import Paper4.Gaps
import Mathlib.Data.Finite.Perm
import Mathlib.SetTheory.Cardinal.Free

/-!
# Paper 4: returning points (Section 14.2)
-/

namespace Paper4

open Topology Filter
open scoped Pointwise

section Returns

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

/-- The point `x` lies in the closure of its later points `γ ^ i • x`, `i ≥ 1`. -/
def Returns (γ : Γ) (x : X) : Prop := x ∈ closure (Set.range fun i : ℕ => γ ^ (i + 1) • x)

/-- A translate of a gap of `γ` is a gap of a conjugate of `γ`. -/
theorem IsGap.smul [ContinuousConstSMul Γ X] {γ : Γ} {W : Set X} (h : IsGap γ W) (g : Γ) :
    IsGap (g * γ * g⁻¹) (g • W) := by
  obtain ⟨U, hU, hUγ, rfl⟩ := h
  have e : (g * γ * g⁻¹) • g • U = g • γ • U := by
    rw [smul_smul, smul_smul]
    congr 1
    group
  refine ⟨g • U, ?_, ?_, ?_⟩
  · rw [← Set.preimage_smul_inv]
    exact hU.preimage (continuous_const_smul g⁻¹)
  · rw [e]
    exact Set.smul_set_mono hUγ
  · rw [e, Set.smul_set_sdiff]

/-- **(98)** If `x` returns under `γ`, no gap of `γ` contains `x`. -/
theorem IsGap.notMem [ContinuousConstSMul Γ X] {γ : Γ} {W : Set X} (h : IsGap γ W) {x : X}
    (hx : Returns γ x) : x ∉ W := by
  obtain ⟨U, hU, hUγ, rfl⟩ := h
  intro hxW
  have hW : IsOpen (γ • U \ U) := by
    rw [← Set.preimage_smul_inv]
    exact (hU.preimage (continuous_const_smul γ⁻¹)).2.sdiff hU.1
  obtain ⟨_, h1, i, rfl⟩ := mem_closure_iff.1 hx _ hW hxW
  -- the levels of the gap are disjoint
  have h2 : γ ^ (i + 1) • x ∈ γ ^ (i + 1) • (γ • U \ U) := Set.smul_mem_smul_set hxW
  have h3 : γ ^ (i + 1) • x ∈ γ ^ 0 • (γ • U \ U) := by rwa [pow_zero, one_smul]
  exact absurd (level_unique hUγ h3 h2) (by omega)

/-- If some point returns under every element of the group, then no finite number of translates of a gap covers
the space, that is, `c = ∞`. -/
theorem gapNumber_eq_top [ContinuousConstSMul Γ X] {x : X} (h : ∀ γ : Γ, Returns γ x) :
    gapNumber Γ X = ⊤ := by
  refine top_le_iff.1 (le_iInf₂ fun k hk => ?_)
  obtain ⟨γ, W, g, hW, hg⟩ := hk
  obtain ⟨i, hi⟩ := hg x
  exact absurd hi ((hW.smul (g i)).notMem (h _))

end Returns

/-- **An invariant totally bounded metric.** If the action preserves a totally bounded metric that induces the
topology, then every point returns under every element. -/
theorem returns_of_totallyBounded {Γ X : Type*} [Group Γ] [MulAction Γ X] [PseudoMetricSpace X]
    [IsIsometricSMul Γ X] (hX : TotallyBounded (Set.univ : Set X)) (γ : Γ) (x : X) : Returns γ x := by
  unfold Returns
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hX (ε / 2) (by positivity)
  -- two of the points `γ ^ i • x` lie in one of finitely many small balls
  have h1 : ∀ i : ℕ, ∃ y ∈ t, γ ^ i • x ∈ Metric.ball y (ε / 2) := fun i => by
    simpa using hcov (Set.mem_univ (γ ^ i • x))
  choose c hc hb using h1
  have := ht.to_subtype
  obtain ⟨i, j, hij, h2⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (⟨c i, hc i⟩ : t)
  have key : ∀ i j : ℕ, i < j → c i = c j → ∃ y ∈ Set.range (fun i : ℕ => γ ^ (i + 1) • x), dist x y < ε := by
    intro i j hij h2
    obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    refine ⟨γ ^ (k + 1) • x, ⟨k, rfl⟩, ?_⟩
    have h3 : dist x (γ ^ (k + 1) • x) = dist (γ ^ i • x) (γ ^ (i + (k + 1)) • x) := by
      rw [pow_add γ i (k + 1), mul_smul, dist_smul]
    rw [h3]
    have h4 := Metric.mem_ball.1 (hb i)
    have h5 := Metric.mem_ball.1 (hb (i + (k + 1)))
    rw [← h2, dist_comm] at h5
    calc dist (γ ^ i • x) (γ ^ (i + (k + 1)) • x) ≤ dist (γ ^ i • x) (c i) + dist (c i) (γ ^ (i + (k + 1)) • x) :=
          dist_triangle _ _ _
      _ < ε := by linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (congrArg Subtype.val h2)
  · exact key j i h (congrArg Subtype.val h2).symm

/-! ### Embedding the free group into a product of finite groups -/

open Paper1

/-- **The free group on two letters with the topology induced by its finite permutation representations.** For every `n`, extend
left multiplication by each generator to a permutation of the words of length at most `n`, keeping its value wherever the product
still has length at most `n`. Paper 1 proves that the resulting homomorphisms embed the free group into the product of these
finite permutation groups. The group acts on itself by left multiplication. -/
def Residual : Type := FreeGroup Bool

namespace Residual

instance : Countable Residual := inferInstanceAs (Countable (FreeGroup Bool))
instance : Nonempty Residual := ⟨(1 : FreeGroup Bool)⟩
instance : MulAction (FreeGroup Bool) Residual := inferInstanceAs (MulAction (FreeGroup Bool) (FreeGroup Bool))

/-- The embedding. -/
noncomputable def embed (x : Residual) : PermGroup := PermGroup.hom (show FreeGroup Bool from x)

noncomputable instance : TopologicalSpace Residual := TopologicalSpace.induced embed inferInstance

theorem isEmbedding_embed : IsEmbedding embed := ⟨⟨rfl⟩, PermGroup.hom_injective⟩

instance : TopologicalSpace.MetrizableSpace Residual := isEmbedding_embed.metrizableSpace

theorem embed_smul (g : FreeGroup Bool) (x : Residual) : embed (g • x) = g • embed x := by
  change PermGroup.hom (g * (show FreeGroup Bool from x)) = _
  rw [_root_.map_mul]
  rfl

instance : ContinuousConstSMul (FreeGroup Bool) Residual := ⟨fun g => by
  rw [isEmbedding_embed.continuous_iff]
  have h : embed ∘ (fun x => g • x) = fun x => g • embed x := funext fun x => embed_smul g x
  rw [h]
  exact (continuous_const_smul g).comp isEmbedding_embed.continuous⟩

theorem isFreeAction : IsFreeAction (FreeGroup Bool) Residual := by
  intro g x h
  change g * (show FreeGroup Bool from x) = _ at h
  exact mul_eq_right.1 h

/-- **(99)** For every element `γ` the points `γ ^ (i!) • x` tend to `x`. -/
theorem tendsto_factorial (γ : FreeGroup Bool) (x : Residual) :
    Tendsto (fun i : ℕ => γ ^ i.factorial • x) atTop (𝓝 x) := by
  rw [isEmbedding_embed.tendsto_nhds_iff]
  have h1 : embed ∘ (fun i : ℕ => γ ^ i.factorial • x) =
      fun i : ℕ => PermGroup.hom γ ^ i.factorial * embed x := by
    funext i
    change embed (γ ^ i.factorial • x) = _
    rw [embed_smul, ← map_pow]
    rfl
  rw [h1]
  have h2 : Tendsto (fun i : ℕ => PermGroup.hom γ ^ i.factorial) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun n => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.card (WordBall n))] with i hi
    -- the order of a permutation of a set with `r` elements divides `r!`
    have h3 : orderOf (PermGroup.hom γ n) ∣ i.factorial := by
      have h4 : Nat.card (Layer n) = (Nat.card (WordBall n)).factorial := Nat.card_perm
      have h5 := orderOf_dvd_natCard (PermGroup.hom γ n)
      rw [h4] at h5
      exact h5.trans (Nat.factorial_dvd_factorial hi)
    change (1 : Layer n) = (PermGroup.hom γ n) ^ i.factorial
    exact (orderOf_dvd_iff_pow_eq_one.1 h3).symm
  have h3 := h2.mul_const (embed x)
  rwa [one_mul] at h3

theorem returns (γ : FreeGroup Bool) (x : Residual) : Returns γ x := by
  refine mem_closure_of_tendsto (tendsto_factorial γ x) (Eventually.of_forall fun i => ?_)
  exact ⟨i.factorial - 1, by
    change γ ^ (i.factorial - 1 + 1) • x = _
    rw [Nat.sub_add_cancel i.factorial_pos]⟩

/-- **The value `∞`** (Section 14.2). On this space no finite number of translates of a gap covers. -/
theorem gapNumber_eq_top : gapNumber (FreeGroup Bool) Residual = ⊤ :=
  Paper4.gapNumber_eq_top (x := (1 : FreeGroup Bool)) fun γ => returns γ _

end Residual

end Paper4
