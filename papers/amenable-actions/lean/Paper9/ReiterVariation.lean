import Paper9.CoverDeck
import Mathlib.Tactic.Linarith

/-! §3.2. The one-sided Reiter test and the sum norm.

Compact support leaves a finite sum on each range fiber. Left multiplication
identifies the two fibers. On their common list the positive part attains
the greatest difference of masses, exactly half the sum of absolute errors.
-/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

/-- The sum norm of the difference between the probabilities at the two ends
of an arrow, using the range fiber at its source as the common index set. -/
def l1Defect (w : D → ℝ) (g : D) :=
  ∑' d : ↥(E.dst ⁻¹' {E.src g}), |w d - w (E.mul g d)|

/-- The compact-uniform normalized Reiter condition with a strict sum norm test. -/
def L1Amenable : Prop :=
  ∀ F : Set D, IsCompact F → ∀ ε : ℝ, 0 < ε → ∃ w : D → ℝ,
    Continuous w ∧ (∀ d, 0 ≤ w d) ∧ HasCompactSupport w ∧
    (∀ x, ∑' d : ↥(E.dst ⁻¹' {x}), w d = 1) ∧ ∀ g ∈ F, E.l1Defect w g < ε

/-- A compact set meets a range fiber in a closed discrete compact subspace. -/
theorem finite_range_section [T1Space X] {K : Set D} (hk : IsCompact K) (x : X) :
    (K ∩ E.dst ⁻¹' {x}).Finite := by
  apply (hk.inter_right (isClosed_singleton.preimage E.dst_continuous)).finite
  apply E.dst_local.isLocalHomeomorphOn.isDiscrete_of_image
  apply Set.Finite.isDiscrete
  apply (finite_singleton x).subset
  rintro _ ⟨d,hd,rfl⟩
  exact hd.2

private theorem support_list [T1Space X] {w : D → ℝ} (hw : HasCompactSupport w) (x : X) :
    ∃ S : Finset D, ∀ d, d ∈ S ↔ E.dst d = x ∧ w d ≠ 0 := by
  have h : {d | E.dst d = x ∧ w d ≠ 0}.Finite :=
    (E.finite_range_section hw x).subset (fun _ hd => ⟨subset_tsupport w hd.2,hd.1⟩)
  exact ⟨h.toFinset,fun _ => h.mem_toFinset⟩

private theorem fiber_sum {x : X} (f : D → ℝ) {S : Finset D}
    (hS : ∀ d ∈ S, E.dst d = x) (cov : ∀ d, E.dst d = x → f d ≠ 0 → d ∈ S) :
    (∑' d : ↥(E.dst ⁻¹' {x}), f d) = ∑ d ∈ S, f d := by
  rw [tsum_subtype (E.dst ⁻¹' {x}) f]
  have zero (d) (hd : d ∉ S) : (E.dst ⁻¹' {x}).indicator f d = 0 := by
    by_cases h : d ∈ E.dst ⁻¹' {x}
    · rw [indicator_of_mem h]
      exact not_ne_iff.mp fun ne => hd (cov d h ne)
    exact indicator_of_notMem h _
  rw [tsum_eq_sum zero]
  exact Finset.sum_congr rfl fun d hd => indicator_of_mem (hS d hd) _

private theorem left_cancel {g d : D} (hd : E.dst d = E.src g) :
    E.mul (E.inv g) (E.mul g d) = d := by
  rw [← E.mul_assoc (E.src_inv g) hd.symm,E.inv_mul,← hd,E.unit_mul]

private theorem right_cancel {g d : D} (hd : E.dst d = E.dst g) :
    E.mul g (E.mul (E.inv g) d) = d := by
  rw [← E.mul_assoc (E.dst_inv g).symm ((E.src_inv g).trans hd.symm),E.mul_inv,← hd,E.unit_mul]

private theorem shift_sum (w : D → ℝ) {g : D} {S : Finset D}
    (hS : ∀ d ∈ S, E.dst d = E.src g) :
    ∑ d ∈ S.image (E.mul g), w d = ∑ d ∈ S, w (E.mul g d) := by
  apply Finset.sum_image
  intro d hd a ha e
  exact (E.left_cancel (hS d hd)).symm.trans
    ((congrArg (E.mul (E.inv g)) e).trans (E.left_cancel (hS a ha)))

private theorem positive_part {ι : Type} (P : ι → Prop) (f : ι → ℝ) (S : Finset ι)
    (hS : ∀ d ∈ S, P d) (cov : ∀ d, P d → f d ≠ 0 → d ∈ S) (total : ∑ d ∈ S, f d = 0) :
    IsGreatest {r | ∃ C : Finset ι, (∀ d ∈ C, P d) ∧ ∑ d ∈ C, f d = r}
      ((∑ d ∈ S, |f d|) / 2) := by
  let p (d) : ℝ := if 0 < f d then f d else 0
  have split_sum : (∑ d ∈ S, |f d|) + ∑ d ∈ S, f d = 2 * ∑ d ∈ S, p d := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : 0 < f d
    · rw [abs_of_pos h,show p d = f d from ite_eq_left h,two_mul]
    rw [abs_of_nonpos (not_lt.mp h),show p d = 0 from ite_eq_right h,neg_add_cancel,mul_zero]
  have value : (∑ d ∈ S, |f d|) / 2 = ∑ d ∈ S, p d := by linarith only [total,split_sum]
  rw [value]
  constructor
  · refine ⟨S.filter (fun d => 0 < f d),fun d hd => hS d (Finset.mem_filter.mp hd).1,?_⟩
    exact Finset.sum_filter _ _
  rintro _ ⟨C,hC,rfl⟩
  rw [← Finset.sum_filter_of_ne (p := fun d => d ∈ S) (fun d hd hn => cov d (hC d hd) hn)]
  refine le_trans (Finset.sum_le_sum (g := p) ?_) (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro d _
    unfold p
    split
    · exact le_rfl
    exact not_lt.mp ‹_›
  · intro d hd
    exact (Finset.mem_filter.mp hd).2
  · intro d _ _
    unfold p
    split
    · exact le_of_lt ‹_›
    exact le_rfl

/-- §3.2. Taking the positive part on the union of both supports realizes
the greatest one-sided difference. It is half the sum of the absolute differences. -/
theorem greatest_variation [T1Space X] {w : D → ℝ} (hw : HasCompactSupport w)
    (mass : ∀ x, ∑' d : ↥(E.dst ⁻¹' {x}), w d = 1) (g : D) :
    IsGreatest {r | ∃ C : Finset D, (∀ d ∈ C, E.dst d = E.src g) ∧
      (∑ d ∈ C, w d) - ∑ d ∈ C.image (E.mul g), w d = r} (E.l1Defect w g / 2) := by
  obtain ⟨A,hA⟩ := E.support_list hw (E.src g)
  obtain ⟨B,hB⟩ := E.support_list hw (E.dst g)
  let S := A ∪ B.image (E.mul (E.inv g))
  have hS (d) (hd : d ∈ S) : E.dst d = E.src g := by
    rcases Finset.mem_union.mp hd with h | h
    · exact ((hA d).mp h).1
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact (E.dst_mul ((E.src_inv g).trans ((hB b).mp hb).1.symm)).trans (E.dst_inv g)
  have first (d) (hd : E.dst d = E.src g) (hne : w d ≠ 0) : d ∈ S :=
    Finset.mem_union_left _ ((hA d).mpr ⟨hd,hne⟩)
  have second (d) (hd : E.dst d = E.dst g) (hne : w d ≠ 0) : E.mul (E.inv g) d ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hB d).mpr ⟨hd,hne⟩))
  have dest (d) (hd : d ∈ S.image (E.mul g)) : E.dst d = E.dst g := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact E.dst_mul (hS a ha).symm
  have cover (d) (hd : E.dst d = E.dst g) (hne : w d ≠ 0) : d ∈ S.image (E.mul g) :=
    Finset.mem_image.mpr ⟨_,second d hd hne,E.right_cancel hd⟩
  let f d := w d - w (E.mul g d)
  have cov (d) (hd : E.dst d = E.src g) (hne : f d ≠ 0) : d ∈ S := by
    by_cases h : w d = 0
    · have ne : w (E.mul g d) ≠ 0 := fun e => hne (sub_eq_zero.mpr (h.trans e.symm))
      have m := second _ (E.dst_mul hd.symm) ne
      rwa [E.left_cancel hd] at m
    exact first d hd h
  have total : ∑ d ∈ S, f d = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib,← E.shift_sum w hS,← E.fiber_sum w hS first,
      ← E.fiber_sum w dest cover,mass,mass,sub_self]
  have eq (C : Finset D) (hc : ∀ d ∈ C, E.dst d = E.src g) :
      (∑ d ∈ C, w d) - ∑ d ∈ C.image (E.mul g), w d = ∑ d ∈ C, f d := by
    rw [E.shift_sum w hc,← Finset.sum_sub_distrib]
  have hn (d) (hd : E.dst d = E.src g) (hne : |f d| ≠ 0) : d ∈ S :=
    cov d hd (fun e => hne (by rw [e,abs_zero]))
  change IsGreatest _ ((∑' d : ↥(E.dst ⁻¹' {E.src g}), |f d|) / 2)
  rw [E.fiber_sum (fun d => |f d|) hS hn]
  obtain ⟨⟨C,hC,he⟩,upper⟩ := positive_part (fun d => E.dst d = E.src g) f S hS cov total
  refine ⟨⟨C,hC,(eq C hC).trans he⟩,?_⟩
  rintro _ ⟨T,hT,rfl⟩
  exact upper ⟨T,hT,(eq T hT).symm⟩

/-- §3.2. For a fixed witness the one-sided tests have exactly half the
sum norm tolerance. The finite support lists also give the usual fiber sums. -/
theorem reiterFunction_iff [T1Space X] [T2Space D] (F : Set D) (ε : ℝ) (w : D → ℝ) :
    E.ReiterFunction F ε w ↔
      Continuous w ∧ (∀ d, 0 ≤ w d) ∧ HasCompactSupport w ∧
      (∀ x, ∑' d : ↥(E.dst ⁻¹' {x}), w d = 1) ∧ ∀ g ∈ F, E.l1Defect w g / 2 ≤ ε := by
  constructor
  · intro h
    obtain ⟨K,hK,sub⟩ := h.supp
    have hw : HasCompactSupport w :=
      HasCompactSupport.of_support_subset_isCompact hK (fun d hd => sub d hd)
    have mass (x : X) : ∑' d : ↥(E.dst ⁻¹' {x}), w d = 1 := by
      obtain ⟨S,hS,one⟩ := h.mass x
      exact (E.fiber_sum w (fun d hd => ((hS d).mp hd).1)
        (fun d hd hn => (hS d).mpr ⟨hd,hn⟩)).trans one
    refine ⟨h.cont,h.nonneg,hw,mass,?_⟩
    intro g hg
    obtain ⟨C,hC,he⟩ := (E.greatest_variation hw mass g).1
    rw [← he,sub_le_iff_le_add']
    exact h.approx g hg C hC
  rintro ⟨hc,hp,hw,mass,test⟩
  refine ⟨hc,hp,⟨tsupport w,hw,fun _ hd => subset_tsupport w hd⟩,?_,?_⟩
  · intro x
    obtain ⟨S,hS⟩ := E.support_list hw x
    refine ⟨S,hS,?_⟩
    exact (E.fiber_sum w (fun d hd => ((hS d).mp hd).1)
      (fun d hd hn => (hS d).mpr ⟨hd,hn⟩)).symm.trans (mass x)
  intro g hg C hC
  rw [← sub_le_iff_le_add']
  exact le_trans ((E.greatest_variation hw mass g).2 ⟨C,hC,rfl⟩) (test g hg)

/-- §3.2. The one-sided definition of topological amenability is equivalent
to the normalized compact-uniform Reiter condition in the sum norm. -/
theorem topAmenable_iff_l1 [T1Space X] [T2Space D] : E.TopAmenable ↔ E.L1Amenable := by
  constructor
  · intro h F hF ε pos
    obtain ⟨w,hw⟩ := h F hF (ε / 2 / 2) (half_pos (half_pos pos))
    obtain ⟨hc,hp,hs,hm,ht⟩ := (E.reiterFunction_iff F _ w).mp hw
    exact ⟨w,hc,hp,hs,hm,fun g hg => by linarith only [pos,ht g hg]⟩
  intro h F hF ε pos
  obtain ⟨w,hc,hp,hs,hm,ht⟩ := h F hF ε pos
  exact ⟨w,(E.reiterFunction_iff F ε w).mpr
    ⟨hc,hp,hs,hm,fun g hg => by linarith only [pos,ht g hg]⟩⟩

end Paper9.Cut.Etale
