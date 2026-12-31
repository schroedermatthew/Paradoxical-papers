import Mathlib.Topology.Maps.Proper.Basic
import Paper8.FiberDimension
import Paper8.FiberModels

/-! §8.3. Every fixed choice of one shifted coordinate in each row
gives an open dense test. A perturbation can be applied to an entire
row since a test reads only one entry of that row. -/

open Set
open scoped Topology
namespace Paper8.Fiber
variable {H P : Type} [Group H] [MetricSpace P] [CompactSpace P] [MulAction H P]
    [ContinuousConstSMul H P] {K : Set P} {d : ℕ}

def test (K : Set P) (a : Fin (d+1) → H × ℕ) : Set (Fin (d+1) × ℕ → C(P,ℝ)) :=
  {f | ∀ x ∈ K, (fun j => f (j,(a j).2) ((a j).1 • x)) ≠ (0 : Fin (d+1) → ℝ)}

theorem open_test (hc : IsCompact K) (a : Fin (d+1) → H × ℕ) : IsOpen (test K a) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let E := Fin (d+1) × ℕ → C(P,ℝ)
  let F (p : E × K) (j : Fin (d+1)) := p.1 (j,(a j).2) ((a j).1 • p.2.val)
  have hf : Continuous F := continuous_pi fun j =>
    ((continuous_apply _).comp continuous_fst).eval
      ((continuous_const_smul _).comp continuous_snd.subtypeVal)
  have he : (test K a)ᶜ = Prod.fst '' {p | F p = 0} := by
    ext f
    simp only [test,mem_compl_iff,mem_ofPred_eq,not_forall,not_not,mem_image,
      Prod.exists,Subtype.exists,exists_prop]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨f,x,hx,h,rfl⟩
    · rintro ⟨g,x,hx,h,rfl⟩
      exact ⟨x,hx,h⟩
  exact isClosed_compl_iff.mp (he.symm ▸ isClosedMap_fst_of_compactSpace _
    (isClosed_eq hf continuous_const))

theorem dense_test (hc : IsCompact K) (hd : DimLE K d) (a : Fin (d+1) → H × ℕ) :
    Dense (test K a) := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨f,hf⟩
  let F (x : P) (j : Fin (d+1)) := f (j,(a j).2) ((a j).1 • x)
  have hF : Continuous F := continuous_pi fun j =>
    (f _).continuous.comp (continuous_const_smul _)
  let E := C(P,Fin (d+1) → ℝ)
  let g (u : E) (p : Fin (d+1) × ℕ) : C(P,ℝ) :=
    ⟨fun x => f p x + u ((a p.1).1⁻¹ • x) p.1,
      (f p).continuous.add ((continuous_apply _).comp
        (u.continuous.comp (continuous_const_smul _)))⟩
  have hg : Continuous g := by
    apply continuous_pi
    intro p
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((f p).continuous.comp continuous_snd).add
      ((continuous_apply _).comp (continuous_fst.eval
        ((continuous_const_smul _).comp continuous_snd)))
  have hz : g 0 = f := by
    ext p x
    exact add_zero _
  have mem : g ⁻¹' U ∈ 𝓝 0 :=
    (hu.preimage hg).mem_nhds (show g 0 ∈ U from hz.symm ▸ hf)
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp mem
  obtain ⟨u,hu',ok⟩ := small_correction hc hd F hF he
  refine ⟨g u,hsub (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hu')),?_⟩
  intro x hx
  convert ok x hx using 1
  ext j
  simp only [g,ContinuousMap.coe_mk,F,inv_smul_smul,Pi.add_apply]

end Paper8.Fiber
