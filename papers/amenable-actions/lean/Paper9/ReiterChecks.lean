import Paper9.ReiterVariation
import Mathlib.Tactic.NormNum

/-! §3.2. The one-object groupoid with two arrows tests both the normalization
and the sharp factor two in the total variation comparison. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale.ReiterChecks

private theorem local_const : IsLocalHomeomorph (fun _ : Bool => ()) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro b
  refine ⟨{b},(isOpen_discrete _).mem_nhds (mem_singleton _),
    .of_continuous_injective_isOpenMap continuous_const ?_ (fun _ _ => isOpen_discrete _)⟩
  intro x y _
  exact Subtype.ext ((show x.val = b from x.property).trans (show y.val = b from y.property).symm)

def two : Etale Unit Bool where
  src _ := ()
  dst _ := ()
  unit _ := false
  inv := id
  mul := xor
  src_local := local_const
  dst_local := local_const
  unit_continuous := continuous_const
  inv_continuous := continuous_id
  mul_continuous := continuous_of_discreteTopology.continuousOn
  src_unit _ := rfl
  dst_unit _ := rfl
  src_inv _ := rfl
  dst_inv _ := rfl
  src_mul _ := rfl
  dst_mul _ := rfl
  unit_mul d := by cases d <;> rfl
  mul_unit d := by cases d <;> rfl
  inv_mul d := by cases d <;> rfl
  mul_inv d := by cases d <;> rfl
  mul_assoc := by intro a b c _ _; cases a <;> cases b <;> cases c <;> rfl

private theorem sum_two (f : Bool → ℝ) (x : Unit) :
    (∑' d : ↥(two.dst ⁻¹' {x}), f d) = f true + f false := by
  rw [tsum_subtype (two.dst ⁻¹' {x}) f,
    show two.dst ⁻¹' {x} = Set.univ from preimage_const_of_mem (mem_singleton _),
    indicator_univ,tsum_fintype,Fintype.sum_bool]

/-- The uniform probability works at every tolerance, even on the entire groupoid. -/
theorem uniform : two.TopAmenable := by
  apply two.topAmenable_iff_l1.mpr
  intro F _ ε pos
  refine ⟨fun _ => 1/2,continuous_const,fun _ => by norm_num,
    HasCompactSupport.of_compactSpace _,fun x => ?_,fun g _ => ?_⟩
  · rw [sum_two (fun _ => 1 / 2),add_halves]
  · simp [l1Defect,pos]

def point (d : Bool) : ℝ := if d then 1 else 0

/-- For a point mass the nonidentity arrow gives disjoint supports. The
one-sided threshold is one and the sum norm is two. -/
theorem sharp : two.ReiterFunction {true} 1 point ∧ two.l1Defect point true = 2 := by
  have eq : two.l1Defect point true = 2 := by
    unfold l1Defect
    rw [sum_two (fun d => |point d - point (two.mul true d)|)]
    norm_num [point,two]
  refine ⟨(two.reiterFunction_iff _ _ _).mpr ⟨continuous_of_discreteTopology,
    ?_,HasCompactSupport.of_compactSpace _,?_,?_⟩,eq⟩
  · intro d
    cases d <;> norm_num [point]
  · intro x
    rw [sum_two]
    norm_num [point]
  · rintro g (rfl : g = true)
    norm_num [eq]

/-- No smaller one-sided tolerance works for the same mass and arrow. -/
theorem fails_below_one {ε : ℝ} (h : ε < 1) : ¬ two.ReiterFunction {true} ε point := by
  intro hw
  have test := ((two.reiterFunction_iff _ _ _).mp hw).2.2.2.2 true (mem_singleton _)
  rw [sharp.2] at test
  linarith only [h,test]

end Paper9.Cut.Etale.ReiterChecks
