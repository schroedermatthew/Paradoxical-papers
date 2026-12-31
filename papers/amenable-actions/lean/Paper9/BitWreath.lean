import Paper9.BitObstruction
import Paper8.WreathDefs

/-! §9.6. The actual homomorphism from the restricted wreath product
to the generated homeomorphism group. -/

open Set Paper8
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

abbrev W (G : Type) [Group G] := Wreath (Multiplicative (ZMod 2)) G G

variable {G Y : Type} [Group G] [MetricSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {U : G → Set Y} (hU : ∀ (g : G) i y, g • y ∈ U (g • i) ↔ y ∈ U i)

def act (w : W G) := transport hU w.right (fun _ i => (w.left.val i).toAdd)

omit [MetricSpace Y] [ContinuousConstSMul G Y] in
lemma act_mk (w : W G) (y z) :
    act hU w (mk U (y,z)) =
    mk U (w.right • y,fun i => (w.left.val i).toAdd + z (w.right⁻¹ * i)) := rfl

omit [MetricSpace Y] [ContinuousConstSMul G Y] in
lemma act_mul (a b : W G) (x : Space U) : act hU (a*b) x = act hU a (act hU b x) := by
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  rw [act_mk,act_mk,act_mk]
  apply mk_eq.mpr
  constructor
  · exact mul_smul _ _ _
  intro i _
  change ((a.left.val i).toAdd + (b.left.val (a.right⁻¹*i)).toAdd) +
    z ((a.right*b.right)⁻¹*i) = _
  rw [mul_inv_rev,mul_assoc,add_assoc]

omit [MetricSpace Y] [ContinuousConstSMul G Y] in
lemma act_one (x : Space U) : act hU 1 x = x := by
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  rw [act_mk]
  apply mk_eq.mpr
  refine ⟨one_smul _ _,fun i _ => ?_⟩
  change 0 + z ((1 : G)⁻¹ * i) = _
  simp

def rep : W G →* (Space U ≃ₜ Space U) where
  toFun w := {
    toFun := act hU w
    invFun := act hU w⁻¹
    left_inv := fun x => by rw [← act_mul,inv_mul_cancel,act_one]
    right_inv := fun x => by rw [← act_mul,mul_inv_cancel,act_one]
    continuous_toFun := transport_cont hU _ (IsLocallyConstant.const _)
    continuous_invFun := transport_cont hU _ (IsLocallyConstant.const _) }
  map_one' := Homeomorph.ext (act_one hU)
  map_mul' a b := Homeomorph.ext (act_mul hU a b)

lemma rep_mk (w : W G) (y z) :
    rep hU w (mk U (y,z)) =
    mk U (w.right • y,fun i => (w.left.val i).toAdd + z (w.right⁻¹ * i)) := rfl

theorem rep_inj [Nonempty Y] (free : Free G Y) (ne : ∀ i, (U i).Nonempty) :
    Function.Injective (rep hU) := by
  intro a b e
  have t (y : Y) := DFunLike.congr_fun e (mk U (y,0))
  simp only [rep_mk,mk_eq,Pi.zero_apply,add_zero] at t
  have r := free (Classical.arbitrary Y) (t _).1
  change a.right = b.right at r
  have l : a.left = b.left := by
    apply Subtype.ext
    funext i
    obtain ⟨y,hy⟩ := ne i
    exact Multiplicative.toAdd.injective ((t (a.right⁻¹ • y)).2 i (by simpa using hy))
  exact SemidirectProduct.ext l r

theorem generators : Gamma hU ≤ (rep hU).range := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨i,rfl⟩|⟨g,rfl⟩)
  · let d : G → Multiplicative (ZMod 2) :=
      fun j => Multiplicative.ofAdd (if j = i then 1 else 0)
    have hd : d ∈ lamps (Multiplicative (ZMod 2)) G := by
      apply (finite_singleton i).subset
      intro j hj
      by_contra e
      exact hj (by simp [d,show j ≠ i from e])
    exact ⟨⟨⟨d,hd⟩,1⟩,Homeomorph.ext fun _ => rfl⟩
  exact ⟨⟨1,g⟩,Homeomorph.ext fun _ => rfl⟩

end Paper9.Bits
