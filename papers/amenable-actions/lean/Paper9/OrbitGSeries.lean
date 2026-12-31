import Paper9.OrbitGCondition
import Paper9.EmbedTheoremF
import Paper9.MeanGroups

/-! Increasing finite radicals and the finite-torsion remark after G(c). -/

open Set MeasureTheory
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G X : Type} [Group G]

def radIn (D : Subgroup G) := (radical D).map D.subtype

theorem tor_image {K : Type} [Group K] (f : G →* K) {x : G}
    (t : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  obtain ⟨n,p,e⟩ := t.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,by rw [← map_pow,e,map_one]⟩

theorem rad_mono {D E : Subgroup G} (le : D ≤ E) [(D.subgroupOf E).FiniteIndex] :
    radIn D ≤ radIn E := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨t,f⟩ := (mem_radical u).mp hu
  let j := Subgroup.inclusion le
  refine ⟨j u,⟨tor_image j t,enlarge_conj _ (D.subgroupOf E) ((f.image j).subset ?_)⟩,rfl⟩
  rintro _ ⟨h,rfl⟩
  let a : D := ⟨h.val.val,h.property⟩
  exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem finite_stab {H : Subgroup G} [H.FiniteIndex] {K : Subgroup G}
    (triv : ∀ x ∈ H, x ∈ K → x = 1) : (K : Set G).Finite := by
  have inj : Function.Injective (fun g : K => (QuotientGroup.mk g.val : G ⧸ H)) := by
    intro g h e
    exact Subtype.ext (inv_mul_eq_one.mp (triv _ (QuotientGroup.eq.mp e)
      (K.mul_mem (K.inv_mem g.property) h.property)))
  exact Set.finite_coe_iff.mp (Finite.of_injective _ inj)

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [Countable G]

def Small (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X] :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    ∀ᵐ x ∂μ, (MulAction.stabilizer G x : Set G).Finite

theorem condition_rad (D : ℕ → Subgroup G) (inc : Monotone D)
    (ex : ∀ g, ∃ n, g ∈ D n) (vp : ∀ n, VirtuallyPolycyclic (D n))
    (up : Monotone fun n => radIn (D n)) (small : ∀ n, Small (D n) X) :
    ConditionN G X := by
  let p : Series G := ⟨D,inc,ex,fun n => radical (D n),fun _ => inferInstance,
    fun n => radical_finite (vp n),up⟩
  refine ⟨p,?_⟩
  intro i μ hp hi g hg
  have : ContinuousConstSMul (D i) X := ⟨fun g => continuous_const_smul g.val⟩
  exact lemma33c (small i μ hp hi) hg

variable [CompactSpace X] [TotallyDisconnectedSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem agreement_rad (dim : CJMST) (D : ℕ → Subgroup G) (inc : Monotone D)
    (ex : ∀ g, ∃ n, g ∈ D n) (vp : ∀ n, VirtuallyPolycyclic (D n))
    (fixed : ∀ n, ∀ g : D n, ∀ x : X, g.val • x = x → g ∈ radical (D n)) :
    Agreement G X := by
  have : ∀ n, Finite (radical (D n)) := fun n => radical_finite (vp n)
  exact PropertyQ.agreement (digits X) (proposition23 D inc ex
    (fun i => radical (D i)) fixed (fun i =>
      dim _ ((vp i).image _ (QuotientGroup.mk'_surjective _))))

theorem finite_torsion [Nonempty X] [PerfectSpace X] (dim : CJMST)
    (p : LocallyVirtuallyPolycyclic G)
    (few : ∀ H : Subgroup G, IsMulFG H → {g : H | IsOfFinOrder g}.Finite)
    (hm : MulAction.IsMinimal G X)
    (fix : ∀ g : G, ∀ x : X, g • x = x → IsOfFinOrder g) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  let D := chain G
  have inc := chain_mono G
  have ex (g : G) : ∃ i, g ∈ D i := ⟨_,chain_mem G g _ (Nat.lt_succ_self _)⟩
  have vp (n) := p (D n) (chain_fg G n)
  have rad (n) (g : D n) (t : IsOfFinOrder g) : g ∈ radical (D n) :=
    ⟨t,(few _ (chain_fg G n)).subset (tor_conj t)⟩
  have up : Monotone (fun i => radIn (D i)) := by
    rintro i j hij _ ⟨u,hu,rfl⟩
    let f := Subgroup.inclusion (inc hij)
    exact ⟨f u,rad _ _ (tor_image f ((mem_radical u).mp hu).1),rfl⟩
  have fixed (i) (g : D i) (x : X) (h : g.val • x = x) : g ∈ radical (D i) := by
    obtain ⟨n,k,e⟩ := (fix _ _ h).exists_pow_eq_one
    exact rad i g (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,k,Subtype.ext e⟩)
  have small (i) : Small (D i) X := by
    intro μ _ _
    have := radical_finite (vp i)
    exact Filter.Eventually.of_forall fun x =>
      (Set.toFinite (radical (D i) : Set (D i))).subset (fun g h => fixed i g x h)
  exact (corollary32N p.amenable hm (condition_rad D inc ex vp up small)).mpr
    (lemma21 (agreement_rad dim D inc ex vp fixed))

end Paper9.OrbitG
