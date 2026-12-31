import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Nilpotent
import Mathlib.SetTheory.Cardinal.Free
import Paper5.ForestRelations
import Paper5.FixedGroveEnds

/-! # Why the full product matters (§7.5)

Write the two digits as the cyclic group of order two. A coinduced
function is specified by its values on the first factor, so the two
constant strings give a closed invariant subspace of the full shift.
-/
noncomputable section
namespace Paper5.FullProduct
open Grove FixedGrove Classical

abbrev K := FreeGroup (Fin 3)
abbrev D := Multiplicative (ZMod 2)
abbrev G := K × D

def ρ : K →* G := MonoidHom.inl K D
theorem inj : Function.Injective ρ := fun _ _ h => congrArg Prod.fst h

def H : Subgroup G := (MonoidHom.fst K D).ker
instance : Finite H := Finite.of_injective (fun d : H => d.val.2) (by
  intro a b h
  exact Subtype.ext (Prod.ext ((show a.val.1 = 1 from a.property).trans
    (show b.val.1 = 1 from b.property).symm) h))

local instance digitTopology : TopologicalSpace D := ⊥
local instance digitDiscrete : DiscreteTopology D := ⟨rfl⟩
local instance digitAction : MulAction G D where
  smul g d := g.2 * d
  one_smul := one_mul
  mul_smul g h d := mul_assoc g.2 h.2 d
local instance digitCont : ContinuousConstSMul G D := ⟨fun _ => continuous_of_discreteTopology⟩
local instance subgroupAction : MulAction H D where
  smul g d := g.val.2 * d
  one_smul := one_mul
  mul_smul g h d := mul_assoc g.val.2 h.val.2 d
local instance subgroupCont : ContinuousConstSMul H D := ⟨fun _ => continuous_of_discreteTopology⟩

abbrev Y := Coind H D
abbrev F := forest ρ inj Unit
abbrev Ω := F.Whole

def encode (f : K → D) : Y :=
  ⟨fun g => g.2⁻¹ * f g.1,by
    intro g d
    change (g.2 * d.val.2)⁻¹ * f (g.1 * d.val.1) = d.val.2⁻¹ * (g.2⁻¹ * f g.1)
    rw [show d.val.1 = 1 from d.property,mul_one,mul_inv_rev,mul_assoc]⟩

def shift : (K → D) ≃ₜ Y where
  toFun := encode
  invFun y g := y.val (ρ g)
  left_inv f := funext fun g => by change (1 : D)⁻¹ * f g = f g; simp
  right_inv y := by
    apply Subtype.ext
    funext g
    let d : H := ⟨(1,g.2),rfl⟩
    have e : ρ g.1 * d.val = g := Prod.ext (mul_one _) (one_mul _)
    exact (y.property (ρ g.1) d).symm.trans (congrArg y.val e)
  continuous_toFun := (continuous_pi fun g : G =>
    (show Continuous (fun f : K → D => g.2⁻¹ * f g.1) from
      (show Continuous (fun t : D => g.2⁻¹ * t) from continuous_of_discreteTopology).comp
      (continuous_apply _))).subtype_mk _
  continuous_invFun := continuous_pi fun g => (continuous_apply (ρ g)).comp continuous_subtypeVal

theorem shift_rule (g : G) (f : K → D) (u : K) :
    shift.symm (g • shift f) u = g.2 * f (g.1⁻¹ * u) := by
  change (g.2⁻¹ * 1)⁻¹ * f (g.1⁻¹ * u) = _
  rw [mul_one,inv_inv]

def constant (d : D) := encode (fun _ => d)

theorem constant_eqv (g : G) (d : D) : constant (g • d) = g • constant d := by
  apply shift.symm.injective
  change shift.symm (shift (fun _ => g • d)) = shift.symm (g • shift (fun _ => d))
  rw [Homeomorph.symm_apply_apply]
  exact funext fun u => (shift_rule g (fun _ => d) u).symm

theorem full : period G (Ω × Y) = 2 := by
  have ht : F.TypeK (↑(2:ℕ)) := by
    convert typeK ρ inj Unit using 1
    norm_num
  let μ := Charge.fixedPoint (Γ := G) () (fun _ => rfl)
  let ν := finiteCharge (Γ := H) (fun _ : D => (1/2 : ℚ))
    (by simp [Fintype.card_multiplicative,ZMod.card]) (fun _ _ => rfl)
  obtain ⟨muQ⟩ := Coind.charge ν
  have free (g : G) (hg : IsOfFinOrder g) (z : Y) (he : g • z = z) : g = 1 := by
    have fk : g.1 = 1 := by
      obtain ⟨n,hn,e⟩ := hg.exists_pow_eq_one
      exact IsOfFinOrder.eq_one' (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n,hn,by simpa using congrArg (MonoidHom.fst K D) e⟩)
    let d : H := ⟨g,fk⟩
    have e : g.2 * Coind.eval z = Coind.eval z := (Coind.eval_smul d z).symm.trans (congrArg Coind.eval he)
    exact Prod.ext fk (mul_right_cancel (e.trans (one_mul _).symm))
  exact (Grove.Family.single_period ht μ Coind.mixing muQ.infinite_period
    (lemma7 (F.lift Y) (fun g z hg he => free g hg z.2 (congrArg Prod.snd he)))).1

def χ : C(Ω × D,ℤ) :=
  charFn ⟨{z | z.2 = 1},(isClopen_discrete ({1} : Set D)).preimage continuous_snd⟩

def b (i : Fin 3) : C(Ω × D,ℤ) :=
  charFn ⟨{z | first z.1 = (i,true)},(first_local.isClopen_fiber _).preimage continuous_fst⟩

theorem delta (z : Ω × D) (i : Fin 3) :
    (pull (ρ (FreeGroup.of i)) (χ * b i) - χ * b i) z =
      χ z * (if (first z.1).1 = i then 0 else 1) := by
  let u := ρ (FreeGroup.of i)
  have f : b i (u • z) = if first z.1 ≠ (i,false) then 1 else 0 := by
    rw [b,charFn_apply]
    exact if_congr (first_cancel i z.1) rfl rfl
  have t : b i z = if first z.1 = (i,true) then 1 else 0 := by
    rw [b,charFn_apply]; exact if_congr Iff.rfl rfl rfl
  have eq : χ (u • z) = χ z := by
    rw [χ,charFn_apply,charFn_apply]
    apply if_congr _ rfl rfl
    change (1 : D) * z.2 = 1 ↔ z.2 = 1
    rw [one_mul]
  change χ (u • z) * b i (u • z) - χ z * b i z = _
  rw [eq,f,t]
  obtain ⟨j,t⟩ := first z.1
  cases t <;> by_cases e : j = i <;> simp [e]

theorem restricted : period G (Ω × D) = 1 := by
  have sum : (2:ℤ) • χ ∈ differences G (Ω × D) := by
    have e : (2:ℤ) • χ = ∑ i : Fin 3, (pull (ρ (FreeGroup.of i)) (χ * b i) - χ * b i) := by
      ext z
      rw [sum_apply,smul_apply]
      simp_rw [delta]
      generalize (first z.1).1 = j
      fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [e]
    exact AddSubgroup.sum_mem _ (fun i _ => by
      simpa only [neg_sub] using (differences G _).neg_mem (sub_pull_mem (ρ (FreeGroup.of i)) (χ * b i)))
  let τ : G := (1,Multiplicative.ofAdd 1)
  have e : (1 : C(Ω × D,ℤ)) = (2:ℤ) • χ - (χ - pull τ χ) := by
    ext z
    have test (x : Ω × D) : χ x = if x.2 = 1 then 1 else 0 := by
      rw [χ,charFn_apply]
      exact if_congr Iff.rfl rfl rfl
    rw [one_apply,sub_apply,sub_apply,smul_apply,pull_apply,test,test]
    change (1:ℤ) = (2:ℤ) • (if z.2 = 1 then (1:ℤ) else 0) -
      ((if z.2 = 1 then 1 else 0) - if τ.2 * z.2 = 1 then 1 else 0)
    exact (show ∀ d : D, (1:ℤ) = (2:ℤ) • (if d = 1 then (1:ℤ) else 0) -
      ((if d = 1 then 1 else 0) - if τ.2 * d = 1 then 1 else 0) by unfold τ; decide) z.2
  apply Nat.eq_one_of_dvd_one
  rw [period_dvd_nat,one_smul,e]
  exact (differences G _).sub_mem sum (sub_pull_mem τ χ)

/-- The full product has period two. The closed invariant copy given
by the two constant strings has period one. -/
theorem example75 :
    period G (Ω × Y) = 2 ∧ period G (Ω × D) = 1 ∧
    Topology.IsClosedEmbedding (fun z : Ω × D => (z.1,constant z.2)) ∧
    ∀ (g : G) (z : Ω × D), ((g • z).1,constant (g • z).2) = g • (z.1,constant z.2) := by
  have c : Continuous constant := continuous_of_discreteTopology
  have i : Function.Injective constant := by
    intro d e h
    exact congrFun (shift.injective (show shift (fun _ => d) = shift (fun _ => e) from h)) 1
  exact ⟨full,restricted, (continuous_fst.prodMk (c.comp continuous_snd)).isClosedEmbedding
    (fun _ _ h => Prod.ext (congrArg (fun p : Ω × Y => p.1) h) (i (congrArg (fun p : Ω × Y => p.2) h))),
    fun g z => Prod.ext rfl (constant_eqv g z.2)⟩

end Paper5.FullProduct
