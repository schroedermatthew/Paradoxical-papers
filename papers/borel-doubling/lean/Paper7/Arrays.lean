import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.Metrizable.Urysohn
import Paper7.Packing

/-! # Paper 7, §4.1. The closed shift of arrays and its clopen rearrangement

The step alphabet may be any finite discrete set. The identity and the
4n+1 generators are the particular alphabet in §4.1. -/

open Function Set
namespace Paper7.Arrays

variable {G S X : Type*} [Group G] (step : S → G) {n : ℕ}

abbrev Raw (G S : Type*) (n : ℕ) := G → Fin n → S × Fin (n+1)

def Legal (y : Raw G S n) : Prop :=
  ∀ h : G, ∀ j : Fin (n+1), ∃! a : S × Fin n, y (h * step a.1) a.2 = (a.1,j)

def Space (n : ℕ) := {y : Raw G S n // Legal step y}

instance : MulAction G (Space step n) where
  smul g y := ⟨fun h => y.val (g⁻¹ * h), fun h j => by
    simpa only [mul_assoc] using y.property (g⁻¹ * h) j⟩
  one_smul y := by
    apply Subtype.ext
    change (fun h => y.val ((1 : G)⁻¹ * h)) = y.val
    simp
  mul_smul g h y := by
    apply Subtype.ext
    change (fun k => y.val ((g*h)⁻¹ * k)) = (fun k => y.val (h⁻¹ * (g⁻¹ * k)))
    simp [mul_assoc]

@[simp] theorem shift (g : G) (y : Space step n) (h : G) :
    (g • y).val h = y.val (g⁻¹ * h) := rfl

/-- Input tag i at the identity specifies both the move and the output tag. -/
def label : Code G (Space step n) n (n+1) :=
  fun p => (step (p.1.val 1 p.2).1, (p.1.val 1 p.2).2)

theorem bijective : Bijective (dispatch (label step (n := n))) := by
  constructor
  · rintro ⟨y,i⟩ ⟨z,k⟩ he
    obtain ⟨s,j,hy⟩ : ∃ s j, y.val 1 i = (s,j) := ⟨_,_, rfl⟩
    obtain ⟨t,l,hz⟩ : ∃ t l, z.val 1 k = (t,l) := ⟨_,_, rfl⟩
    simp only [dispatch,label,hy,hz,Prod.mk.injEq] at he
    obtain ⟨e,rfl⟩ := he
    have h1 : (step s • y).val (1 * step s) i = (s,j) := by simp [hy]
    have h2 : (step s • y).val (1 * step t) k = (t,j) := by rw [e]; simp [hz]
    have hh := ((step s • y).property 1 j).unique (y₁ := (s,i)) (y₂ := (t,k)) h1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    exact Prod.ext (MulAction.injective _ e) rfl
  · rintro ⟨z,j⟩
    obtain ⟨⟨s,i⟩,hi,_⟩ := z.property 1 j
    have h : ((step s)⁻¹ • z).val 1 i = (s,j) := by simpa using hi
    exact ⟨((step s)⁻¹ • z,i), by simp only [dispatch,label,h,smul_inv_smul]⟩

section Topology
variable [TopologicalSpace S] [DiscreteTopology S] [Finite S]

instance : TopologicalSpace (Space step n) :=
  inferInstanceAs (TopologicalSpace {y : Raw G S n // Legal step y})

theorem closed : IsClosed {y : Raw G S n | Legal step y} := by
  let w := fun (h : G) (y : Raw G S n) (a : S × Fin n) => y (h * step a.1) a.2
  have hw : ∀ h, Continuous (w h) := fun h => continuous_pi fun a =>
    (continuous_apply a.2).comp (continuous_apply (h * step a.1))
  unfold Legal
  simp only [ofPred_forall]
  refine isClosed_iInter fun h => isClosed_iInter fun j => ?_
  exact (isClosed_discrete {u : S × Fin n → S × Fin (n+1) |
    ∃! a : S × Fin n, u a = (a.1,j)}).preimage (hw h)

instance : CompactSpace (Space step n) := isCompact_iff_compactSpace.mp (closed step).isCompact

instance [Countable G] : TopologicalSpace.MetrizableSpace (Space step n) :=
  TopologicalSpace.MetrizableSpace.subtype {y : Raw G S n | Legal step y}

instance : ZeroDimensionalSpace (Space step n) :=
  inferInstanceAs (ZeroDimensionalSpace {y : Raw G S n // Legal step y})

instance : ContinuousConstSMul G (Space step n) where
  continuous_const_smul g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun h => (continuous_apply (g⁻¹ * h)).comp continuous_subtypeVal

/-- The clopen bijection on the entire array space. -/
theorem rearrangement : ClopenEquiv G (Space step n) n (n+1) := by
  have h : IsLocallyConstant (fun p : Space step n × Fin n => p.1.val 1 p.2) := by
    apply (IsLocallyConstant.iff_continuous _).mpr
    apply continuous_prod_of_discrete_right.mpr
    exact fun i => (continuous_apply i).comp ((continuous_apply 1).comp continuous_subtypeVal)
  have e : IsLocallyConstant (label step (n := n)) := h.comp fun a => (step a.1,a.2)
  exact ⟨_,e.range_finite,e,bijective step⟩

end Topology

section Recording
variable [MulAction G X] (L : Code S X n (n+1))

def actionCode : Code G X n (n+1) := fun p => (step (L p).1, (L p).2)

/-- A label at h * s is a preimage with first component s⁻¹ h⁻¹ x. -/
theorem record_legal (hL : Bijective (dispatch (actionCode step L))) (x : X) :
    Legal step (fun g i => L (g⁻¹ • x,i)) := by
  intro h j
  obtain ⟨⟨z,i⟩,hz⟩ := hL.2 (h⁻¹ • x,j)
  let s := (L (z,i)).1
  have ea : step s • z = h⁻¹ • x := congrArg Prod.fst hz
  have eb : L (z,i) = (s,j) := Prod.ext rfl (congrArg (Prod.snd (α := X)) hz)
  have ec : (h * step s)⁻¹ • x = z := by rw [mul_inv_rev,mul_smul,← ea,inv_smul_smul]
  refine ⟨(s,i), ?_, ?_⟩
  · change L ((h * step s)⁻¹ • x,i) = (s,j)
    rw [ec, eb]
  · rintro ⟨t,k⟩ ht
    change L ((h * step t)⁻¹ • x,k) = (t,j) at ht
    have ed : ((h * step t)⁻¹ • x,k) = (z,i) := by
      apply hL.1
      rw [hz,dispatch,actionCode,ht]
      simp [mul_smul]
    rw [ed] at ht
    exact Prod.ext (congrArg (Prod.fst (β := Fin (n+1))) ht.symm) (congrArg (Prod.snd (α := X)) ed)

variable (hL : Bijective (dispatch (actionCode step L)))

def record (x : X) : Space step n :=
  ⟨fun g i => L (g⁻¹ • x,i), record_legal step L hL x⟩

theorem equivariant (g : G) (x : X) :
    record step L hL (g • x) = g • record step L hL x := by
  apply Subtype.ext
  funext h i
  change L (h⁻¹ • g • x,i) = L ((g⁻¹*h)⁻¹ • x,i)
  rw [mul_inv_rev,inv_inv,mul_smul]

variable [TopologicalSpace S] [TopologicalSpace X] [ContinuousConstSMul G X]

theorem continuous_record (hc : IsLocallyConstant L) : Continuous (record step L hL) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun g => continuous_pi fun _ =>
    hc.continuous.comp ((continuous_const_smul g⁻¹).prodMk continuous_const)

include hL
/-- Theorem A, transfer of every exclusion to the universal array space. -/
theorem excluded [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (Space step n)]
    [BorelSpace (Space step n)] (hc : IsLocallyConstant L)
    {a b : ℕ} (hx : ¬ Packs G X a b) : ¬ Packs G (Space step n) a b :=
  fun h => hx (pullback _ (equivariant step L hL) (continuous_record step L hL hc).measurable h)

end Recording
end Paper7.Arrays
