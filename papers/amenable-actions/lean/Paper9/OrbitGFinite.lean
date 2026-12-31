import Paper9.OrbitGClopen
import Paper9.AFLocallyFinite

/-! The finite-group branch of Lemma 29. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Tower Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]

open ProbabilityTheory

omit [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X] in
theorem no_fix_finite [Finite G] (free : FreeAE G X) (x : X) (a : G) (ha : a ≠ 1) :
    a • x ≠ x := by
  let S := {y | Embed.Orbit G x y}
  have fs : S.Finite := finite_range (fun g : G => g • x)
  have xs : x ∈ S := ⟨1,one_smul _ _⟩
  have move (g : G) (z) (h : z ∈ S) : g • z ∈ S := by
    obtain ⟨k,rfl⟩ := h
    exact ⟨g*k,mul_smul _ _ _⟩
  let μ := uniformOn S
  have m (U : Set X) : μ U = ((S ∩ U).ncard : ℝ≥0∞) / S.ncard := by
    unfold μ
    rw [uniformOn,cond_apply fs.measurableSet,Measure.count_apply_finite _ fs,
      Measure.count_apply_finite _ (fs.inter_of_left _),← ncard_eq_toFinset_card _ fs,
      ← ncard_eq_toFinset_card _ (fs.inter_of_left _),ENNReal.div_eq_inv_mul]
  have prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn fs ⟨x,xs⟩
  have inv : SMulInvariantMeasure G X μ := by
    constructor
    intro g U _
    have b : BijOn (fun z => g • z) (S ∩ (fun z => g • z) ⁻¹' U) (S ∩ U) := by
      refine ⟨fun _ h => ⟨move g _ h.1,h.2⟩,(MulAction.injective g).injOn,?_⟩
      exact fun z h => ⟨g⁻¹ • z,⟨move g⁻¹ _ h.1,
        show g • g⁻¹ • z ∈ U by rw [smul_inv_smul]; exact h.2⟩,smul_inv_smul _ _⟩
    rw [m,m,b.ncard_eq]
  intro ax
  have h := free μ prob inv a ha
  rw [m] at h
  have ne : (S ∩ {z : X | a • z = z}).ncard ≠ 0 :=
    ncard_ne_zero_of_mem (show x ∈ S ∩ {z : X | a • z = z} from ⟨xs,ax⟩)
      (fs.inter_of_left _)
  exact (ENNReal.div_pos (Nat.cast_ne_zero.mpr ne) (ENNReal.natCast_ne_top _)).ne' h

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
theorem finite_approx [Finite G] (free : FreeAE G X) : TowerApprox G X := by
  let E := Germ.subgroup X (⊤ : Subgroup G) (Set.toFinite _)
  have t : GTower G E.r := by
    refine ⟨⟨E.eqv,E.closed,E.move,?_⟩,?_⟩
    · intro x
      have avoid : ∀ᶠ p in 𝓝 (x,x), ∀ g : G, g • p.1 = p.2 → p.1 = p.2 := by
        refine eventually_all.mpr fun g => ?_
        by_cases e : g = 1
        · subst g; exact Eventually.of_forall fun p h => (one_smul G _).symm.trans h
        · filter_upwards [(isOpen_ne_fun ((continuous_const_smul g).comp continuous_fst)
            continuous_snd).mem_nhds (show g • x ≠ x from no_fix_finite free x g e)]
            with p hp using fun h => (hp h).elim
      rw [nhds_prod_eq] at avoid
      obtain ⟨U,u,V,v,sub⟩ := mem_prod_iff.mp avoid
      obtain ⟨W,h,o,w⟩ := mem_nhds_iff.mp (inter_mem u v)
      refine ⟨W,o,w,?_⟩
      rintro y hy z hz ⟨g,_,e⟩
      exact sub (show (y,z) ∈ U ×ˢ V from ⟨(h hy).1,(h hz).2⟩) g e
    · rintro x _ ⟨g,hg,rfl⟩
      exact ⟨g,rfl,Eventually.of_forall fun _ => ⟨g,hg,rfl⟩⟩
  intro I n _
  refine ⟨_,t,?_⟩
  intro x g _
  have empty : bad {y | E.r x y} g = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => h.2 (E.eqv.trans h.1
      (show E.r _ _ from ⟨g,Subgroup.mem_top g,rfl⟩))
  rw [empty,ncard_empty,mul_zero]
  exact Nat.zero_le _

end Paper9.OrbitG
