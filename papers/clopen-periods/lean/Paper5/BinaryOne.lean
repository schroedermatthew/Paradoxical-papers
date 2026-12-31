import Mathlib.SetTheory.Cardinal.Free
import Paper5.ForestRelations
import Paper5.FixedGroveEnds
import Paper5.ReductionModels

/-! # The two-bit shift at period one (§1.3)

At each vertex keep the positive edges pointing into it. The first
letter identity says that their divergence is one.
-/
noncomputable section
namespace Paper5.FixedGrove
open Grove Classical Paper1 Reduction

variable {G : Type} [Group G] (φ : FreeGroup Bool →* G) (inj : Function.Injective φ)

local notation "Φ" => forest φ inj Unit

def twoBits : C((Φ).Whole,Shift G Bool) :=
  ⟨fun z v i => decide (first (v⁻¹ • z) ≠ (i,true)),by
    refine continuous_pi fun v => continuous_pi fun i => ?_
    exact (show Continuous (fun l : Bool × Bool => decide (l ≠ (i,true))) from
      continuous_of_discreteTopology).comp (first_local.continuous.comp (continuous_const_smul _))⟩

theorem bits_equivariant (g : G) (z : (Φ).Whole) : twoBits φ inj (g • z) = g • twoBits φ inj z := by
  funext v i
  change decide (first (v⁻¹ • g • z) ≠ (i,true)) =
    decide (first ((g⁻¹ * v)⁻¹ • z) ≠ (i,true))
  rw [mul_inv_rev,inv_inv,mul_smul]

def testBit (N : SubMulAction G (Shift G Bool)) (i : Bool) : C(N,ℤ) :=
  ⟨fun y => if y.val 1 i then 1 else 0,
    (show Continuous (fun t : Bool => if t then (1:ℤ) else 0) from
      continuous_of_discreteTopology).comp ((continuous_apply i).comp
        ((continuous_apply (1 : G)).comp continuous_subtypeVal))⟩

theorem divergence (N : SubMulAction G (Shift G Bool)) (y : N) (z : (Φ).Whole)
    (h : y.val = twoBits φ inj z) :
    (∑ i : Bool, (testBit N i - pull (φ (FreeGroup.of i)) (testBit N i))) y = 1 := by
  have eval (x : N) (w : (Φ).Whole) (hx : x.val = twoBits φ inj w) (i : Bool) :
      testBit N i x = if first w = (i,true) then 0 else 1 := by
    change (if x.val 1 i then (1:ℤ) else 0) = _
    rw [hx]
    change (if decide (first ((1 : G)⁻¹ • w) ≠ (i,true)) then (1:ℤ) else 0) = _
    by_cases e : first w = (i,true) <;> simp [e]
  have step (i : Bool) : (testBit N i - pull (φ (FreeGroup.of i)) (testBit N i)) y =
      if (first z).1 = i then 0 else 1 := by
    let g := φ (FreeGroup.of i)
    have e : (g • y).val = twoBits φ inj (g • z) := by
      change g • y.val = _
      rw [h,bits_equivariant]
    change testBit N i y - testBit N i (g • y) = _
    rw [eval y z h,eval _ _ e]
    have c : (if first (g • z) = (i,true) then (0:ℤ) else 1) =
        if first z ≠ (i,false) then 0 else 1 := if_congr (first_cancel i z) rfl rfl
    rw [c]
    obtain ⟨j,t⟩ := first z
    cases t <;> by_cases he : j = i <;> simp [he]
  rw [sum_apply]
  simp_rw [step]
  cases (first z).1 <;> simp

include inj in
/-- In the rank-two case the shift needs only two bits per vertex. -/
theorem binary_one [Countable G] :
    ∃ N : SubMulAction G (Shift G Bool), IsClosed (N : Set (Shift G Bool)) ∧
      Nonempty N ∧ MulAction.IsMinimal G N ∧ period G N = 1 ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X)
        (_ : MulAction G X) (_ : ContinuousConstSMul G X),
        IsFreeAction G X ∧ period G (N × X) = 1 := by
  have : Infinite G := Infinite.of_injective φ inj
  have : Nonempty (Φ).Whole := ⟨((forest φ inj Unit).whole_at ()).choose⟩
  obtain ⟨M,cl,ne,hm⟩ := exists_minimal_subset (Γ := G) (Y := (Φ).Whole)
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp cl.isCompact
  let q : C(M,Shift G Bool) := ⟨fun z => twoBits φ inj z.val,
    (twoBits φ inj).continuous.comp continuous_subtypeVal⟩
  have eqv (g : G) (x : M) : q (g • x) = g • q x := bits_equivariant φ inj g x.val
  let N : SubMulAction G (Shift G Bool) :=
    { carrier := Set.range q
      smul_mem' := by
        rintro g _ ⟨x,rfl⟩
        exact ⟨_,eqv g x⟩ }
  let p : C(M,N) := ⟨fun x => ⟨q x,Set.mem_range_self x⟩,q.continuous.subtype_mk _⟩
  have onto : Function.Surjective p := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  have hp : period G N = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [period_dvd_nat,one_smul]
    have e : (1 : C(N,ℤ)) = ∑ i : Bool, (testBit N i - pull (φ (FreeGroup.of i)) (testBit N i)) := by
      ext y
      obtain ⟨x,rfl⟩ := onto y
      exact (divergence φ inj N (p x) x.val rfl).symm
    rw [e]
    exact AddSubgroup.sum_mem _ (fun _ _ => sub_pull_mem _ _)
  obtain ⟨V,t,c,a,u,f,_⟩ := rational_free_charge G
  refine ⟨N,(isCompact_range q.continuous).isClosed,Nonempty.map p ne.to_subtype,⟨?_⟩,hp,
    V,t,c,a,u,f,PeriodOne.period_one_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl) hp⟩
  intro y w
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨z,rfl⟩ := onto w
  apply map_mem_closure p.continuous (MulAction.dense_orbit G x z)
  rintro _ ⟨g,rfl⟩
  exact ⟨g,Subtype.ext (eqv g x).symm⟩

end Paper5.FixedGrove
