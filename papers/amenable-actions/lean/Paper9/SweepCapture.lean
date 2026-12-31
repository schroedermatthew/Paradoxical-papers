import Paper9.SweepZone
import Paper9.SweepBounds
import Paper9.SweepMass
import Paper9.CutFolner

/-! §7.1. Lemma 17. Greedy disjoint shapes and the multiplicity
layers of a single Følner set replace random permutations. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X] [BorelSpace X]

lemma symmetric (a : Amenable G) (b : Boundary G X) (one : 1 ∈ T)
    (symm : ∀ t ∈ T, t⁻¹ ∈ T) {δ : ℝ} (pos : 0 < δ) :
    ∃ R : X → X → Prop, GTower G R ∧ Miss R T δ := by
  let η := δ / ((T.card : ℝ) + 3)
  have z : 0 < η := by unfold η; positivity
  have ct : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one⟩)
  obtain ⟨F,f,h⟩ := a T one (η*η/T.card) (by positivity)
  obtain ⟨U,u,reg,m⟩ := zone b T F z
  obtain ⟨p,e⟩ := run z one symm u.2.isClosed_compl.isCompact
    (K := Uᶜ) (F := F) reg
  have count (x) (hx : x ∈ Uᶜ) : ((live F p.P x).card : ℝ) ≤ F.card * η := by
    apply le_of_mul_le_mul_left _ z
    apply (density (e x hx) one).trans
    have l : ((T*F).card : ℝ) - F.card < η*η/T.card * F.card := by linarith
    apply (mul_le_mul_of_nonneg_left l.le ct.le).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ ct.ne']
    ring
  refine ⟨linked p,tower p,?_⟩
  intro μ hp hi
  have d := price μ p z (left_over μ f p.cl u count z (m _ hp hi))
  rw [show ((T.card : ℝ)+3)*η = δ from mul_div_cancel₀ _ (by positivity)] at d
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr d

end Paper9.Tower.Sweep

open MeasureTheory
open scoped Pointwise
namespace Paper9.Tower

theorem lemma17 {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X] [BorelSpace X]
    (a : Amenable G) (b : Boundary G X) : Capture G X := by
  classical
  intro T δ pos
  let S : Finset G := insert 1 (T ∪ T⁻¹)
  have inv : ∀ t ∈ S, t⁻¹ ∈ S := by
    intro t h
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_inv] at h ⊢
    rcases h with rfl|h|h
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨t,h,rfl⟩)
    obtain ⟨g,hg,rfl⟩ := h
    exact Or.inr (Or.inl (by simpa))
  obtain ⟨R,r,m⟩ := Sweep.symmetric a b (Finset.mem_insert_self _ _) inv pos
  refine ⟨R,r,fun μ hp hi => lt_of_le_of_lt (measure_mono ?_) (m μ hp hi)⟩
  exact fun x n h => n fun g hg => h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))

end Paper9.Tower
