import Mathlib.GroupTheory.Coset.Basic
import Paper8.TowerMass

/-! §§1.1 and 4.3. Pull back the probabilities along an equivariant map,
or restrict the acting group by summing over the right cosets of a subgroup.
The latter operation contracts the ℓ¹ norm for any subgroup index. -/

noncomputable section
open Paper8.Tower

namespace Paper8.TopologicallyAmenable

variable {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y]

theorem factorDomain (ha : TopologicallyAmenable G X) (f : Y → X)
    (hc : Continuous f) (he : ∀ g : G, ∀ y : Y, f (g • y) = g • f y) :
    TopologicallyAmenable G Y := by
  intro L δ hδ
  obtain ⟨μ,hμ,hn,ht,heq⟩ := ha L δ hδ
  refine ⟨μ ∘ f,hμ.comp hc,fun y => hn (f y),fun y => ht (f y),?_⟩
  intro g hg y
  simpa only [Function.comp_apply,he] using heq g hg (f y)

/-- A right-coset decomposition compatible with the left action of H. -/
private lemma coordinates (H : Subgroup G) :
    ∃ e : H × (G ⧸ H) ≃ G, ∀ a b : H, ∀ i, e (a * b, i) = a.val * e (b, i) := by
  choose c hc using QuotientGroup.mk_surjective (s := H)
  have h (x : G) : x * c (↑x⁻¹) ∈ H := by
    simpa using (QuotientGroup.eq.mp (hc (↑x⁻¹)).symm)
  refine ⟨⟨fun z => z.1.val * (c z.2)⁻¹, fun x => (⟨_,h x⟩, ↑x⁻¹),?_,?_⟩,?_⟩
  · rintro ⟨a,i⟩
    have eq : (↑(a.val * (c i)⁻¹)⁻¹ : G ⧸ H) = i := by
      rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (H.inv_mem a.property), hc]
    refine Prod.ext (Subtype.ext ?_) eq
    change a.val * (c i)⁻¹ * c (↑(a.val * (c i)⁻¹)⁻¹) = a.val
    rw [eq, inv_mul_cancel_right]
  · intro x
    exact mul_inv_cancel_right x _
  · intro a b i
    exact mul_assoc _ _ _

section
variable {I J Z : Type} (e : I × J ≃ Z)

/-- Sum along the fibers of a product parametrization. -/
def compress (u : Weights Z) : Weights I :=
  ⟨fun i => ∑' j, u (e (i,j)), by
    apply Memℓp.of_summable (by simp)
    simpa only [ENNReal.toReal_one, Real.rpow_one, Function.comp_apply] using
      (e.summable_iff.mpr u.memℓp.summable_of_one).prod.norm⟩

lemma compress_total (u : Weights Z) :
    ∑' i, compress e u i = ∑' z, u z := by
  rw [← e.tsum_eq u]
  exact (e.summable_iff.mpr u.memℓp.summable_of_one).tsum_prod.symm

lemma contract {f g : Z → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' i, |(∑' j, f (e (i,j))) - ∑' j, g (e (i,j))|) ≤ ∑' z, |f z - g z| := by
  have sf : Summable (fun z => f (e z)) := e.summable_iff.mpr hf
  have sg : Summable (fun z => g (e z)) := e.summable_iff.mpr hg
  rw [← e.tsum_eq (fun z => |f z - g z|), (sf.sub sg).abs.tsum_prod]
  refine Summable.tsum_le_tsum ?_ (sf.prod.sub sg.prod).abs (sf.sub sg).abs.prod
  intro i
  rw [← (sf.prod_factor i).tsum_sub (sg.prod_factor i)]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
    (((sf.prod_factor i).sub (sg.prod_factor i)).norm)

lemma compress_continuous : Continuous (compress e) := by
  suffices LipschitzWith 1 (compress e) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, lp.norm_eq_tsum_rpow
    (p := 1) (by simp), ENNReal.toReal_one, Real.rpow_one, one_div, inv_one,
    Real.norm_eq_abs]
  exact contract e u.memℓp.summable_of_one v.memℓp.summable_of_one

end

private lemma compress_defect {H : Subgroup G} {J : Type} (e : H × J ≃ G)
    (he : ∀ a b : H, ∀ i, e (a * b, i) = a.val * e (b, i))
    (a : H) (u v : Weights G) :
    (∑' i : H, |compress e u (a * i) - compress e v i|) ≤
      ∑' z, |u (a.val * z) - v z| := by
  let t := Equiv.mulLeft a.val
  have hs : Summable (u ∘ t) := t.summable_iff.mpr u.memℓp.summable_of_one
  have eq (i : H) : compress e u (a * i) = ∑' j, (u ∘ t) (e (i,j)) := by
    exact tsum_congr (fun j => congrArg u (he a i j))
  simp_rw [eq]
  exact contract e hs v.memℓp.summable_of_one

/-- Restrict topological amenability to a subgroup, with no index bound. -/
theorem subgroup (ha : TopologicallyAmenable G X) (H : Subgroup G) :
    TopologicallyAmenable H X := by
  classical
  intro L δ hδ
  obtain ⟨μ,hμ,hn,ht,heq⟩ := ha (L.image Subtype.val) δ hδ
  obtain ⟨e,he⟩ := coordinates H
  refine ⟨compress e ∘ μ,(compress_continuous e).comp hμ,
    fun x i => tsum_nonneg (fun j => hn x (e (i,j))),
    fun x => (compress_total e (μ x)).trans (ht x),?_⟩
  intro a ha' x
  exact (compress_defect e he a (μ (a.val • x)) (μ x)).trans_lt
    (heq a.val (Finset.mem_image_of_mem _ ha') x)

end Paper8.TopologicallyAmenable
