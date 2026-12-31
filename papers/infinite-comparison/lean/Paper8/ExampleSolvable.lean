import Paper8.ExampleLift
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Abelianization.Defs

/-! §10.2. Uniform finite samples for all solvable groups by induction
on derived length. Repetitions in a sample are allowed. -/

noncomputable section
namespace Paper8.Sample

local instance (G : Type) [Group G] : MulAction G Unit where
  smul _ _ := ()
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {G : Type} [Group G]

theorem approx_unit : Approx G ↔ Good G Unit := by
  constructor
  · intro ha L ε he
    obtain ⟨I,fi,ni,p,hp⟩ := ha L ε he
    exact ⟨I,fi,ni,fun i _ => p i,fun i => IsLocallyConstant.const _,fun g hg _ => hp g hg⟩
  · intro ha L ε he
    obtain ⟨I,fi,ni,p,_,hp⟩ := ha L ε he
    exact ⟨I,fi,ni,fun i => p i (),fun g hg => hp g hg ()⟩

private theorem abelianization_step (ha : Approx (commutator G)) : Approx G := by
  let π := (Group.Abelianization.of : G →* Group.Abelianization G)
  choose s hs using Group.Abelianization.surjective_of G
  have mem (g : G) (q : Group.Abelianization G) : (s (π g * q))⁻¹ * (g * s q) ∈ commutator G := by
    rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,map_mul,hs,hs]
    exact inv_mul_cancel _
  exact approx_unit.mpr ((approx_unit.mp (Approx.comm (Group.Abelianization G))).lift ha π s
    (commutator G).subtype (fun g q => ⟨_,mem g q⟩)
    (fun g q => (mul_inv_cancel_left _ _).symm) id continuous_id (fun _ _ => rfl))

private theorem derived (n : ℕ) (h : Subgroup.derivedSeries G n = ⊥) : Approx G := by
  induction n generalizing G with
  | zero =>
    have eq (g : G) : g = 1 := Subgroup.mem_bot.mp (h ▸
      (show g ∈ Subgroup.derivedSeries G 0 from Subgroup.mem_top _))
    intro L ε he
    refine ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun g _ => ⟨Equiv.refl _,?_⟩⟩
    simp [err,eq g,he]
  | succ n ih =>
    apply abelianization_step
    apply ih
    have hm (m : ℕ) : (Subgroup.derivedSeries (commutator G) m).map (commutator G).subtype =
        Subgroup.derivedSeries G (m+1) := by
      induction m with
      | zero => rw [Subgroup.derivedSeries_one,Subgroup.derivedSeries_zero,Subgroup.map_top,
          Subgroup.range_subtype]
      | succ m hm =>
        rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator,hm,
          Subgroup.derivedSeries_succ G (m+1)]
    exact (Subgroup.map_injective (commutator G).subtype_injective)
      (by rw [hm,h,Subgroup.map_bot])

theorem Approx.solvable (G : Type) [Group G] [Group.IsSolvable G] : Approx G := by
  obtain ⟨n,h⟩ := (Group.isSolvable_def G).mp inferInstance
  exact derived n h

end Paper8.Sample
