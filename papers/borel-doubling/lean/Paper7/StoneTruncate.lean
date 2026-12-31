import Paper7.StonePorts
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Separation

/-! # Uniform truncation and a locally constant choice of a low-cost port -/
open Function Set Filter Topology TopologicalSpace Classical
open scoped lp
noncomputable section
namespace Paper7.Stone.Ports
variable {V G : Type} [TopologicalSpace V]

theorem coordinate {p : V → ℓ¹(G, ℝ)} (cp : Continuous p) (g : G) :
    Continuous (fun x => p x g) :=
  (lp.evalCLM ℝ (fun _ : G => ℝ) 1 g).continuous.comp cp

theorem truncate [CompactSpace V] (p : V → ℓ¹(G, ℝ)) (cp : Continuous p)
    (pos : ∀ x g, 0 ≤ p x g) (mass : ∀ x, HasSum (p x) 1) :
    ∃ F : Finset G, ∀ x, 9/10 < ∑ g ∈ F, p x g := by
  let U (A : Finset G) := {x | 9/10 < ∑ g ∈ A, p x g}
  have op (A : Finset G) : IsOpen (U A) :=
    isOpen_lt continuous_const (continuous_finsetSum A (fun g _ => coordinate cp g))
  have cover : (univ : Set V) ⊆ ⋃ A, U A := by
    intro x _
    have t : Tendsto (fun A : Finset G => ∑ g ∈ A, p x g) atTop (𝓝 1) := mass x
    exact mem_iUnion.mpr (t.eventually (lt_mem_nhds (show (9:ℝ)/10 < 1 by norm_num))).exists
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U op cover
  refine ⟨T.biUnion id,fun x => ?_⟩
  obtain ⟨A,hA,h⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  exact lt_of_lt_of_le (show 9/10 < ∑ g ∈ A, p x g from h)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun g hg => Finset.mem_biUnion.mpr ⟨A,hA,hg⟩) (fun i _ _ => pos x i))

theorem small [CompactSpace V] [ZeroDimensionalSpace V] (w : V → Fin 3 → ℝ)
    (cw : ∀ i, Continuous (fun x => w x i)) (hw : ∀ x, ∑ i, w x i ≤ 1) :
    ∃ f : V → Fin 3, IsLocallyConstant f ∧ ∀ x, w x (f x) < 2/5 := by
  have ex (x : V) : ∃ i, w x i < 2/5 := by
    by_contra! bad
    have sum := hw x
    rw [Fin.sum_univ_three] at sum
    linarith [bad 0,bad 1,bad 2]
  choose i hi using ex
  have basis (x : V) : ∃ U : Set V, IsClopen U ∧ x ∈ U ∧ U ⊆ {y | w y (i x) < 2/5} :=
    isTopologicalBasis_isClopen.exists_subset_of_mem_open (hi x)
      (isOpen_lt (cw (i x)) continuous_const)
  choose U cl mem sub using basis
  obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover U (fun x => (cl x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  suffices aux : ∀ S : Finset V, ∃ f : V → Fin 3, IsLocallyConstant f ∧
      ∀ x ∈ ⋃ y ∈ S, U y, w x (f x) < 2/5 by
    obtain ⟨f,cf,h⟩ := aux T
    exact ⟨f,cf,fun x => h x (ht (mem_univ x))⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by rw [IsLocallyConstant.iff_eventually_eq]; simp,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨f,cf,h⟩ := ih
    refine ⟨fun x => if x ∈ U a then i a else f x,?_,?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      by_cases hx : x ∈ U a
      · filter_upwards [(cl a).isOpen.mem_nhds hx] with y hy
        simp [hx,hy]
      · filter_upwards [(cl a).isClosed.isOpen_compl.mem_nhds hx,
          (IsLocallyConstant.iff_eventually_eq _).mp cf x] with y hy e
        simp [hx,show y ∉ U a from hy,e]
    · intro x hx
      by_cases ha : x ∈ U a
      · simp only [ite_eq_left ha]
        exact sub a ha
      · simp only [ite_eq_right ha]
        apply h x
        obtain ⟨y,hy,e⟩ := mem_iUnion₂.mp hx
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (ha e).elim
        exact mem_iUnion₂.mpr ⟨y,hy,e⟩

end Paper7.Stone.Ports
