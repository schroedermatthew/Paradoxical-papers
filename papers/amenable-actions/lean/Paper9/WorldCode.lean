import Paper9.WorldTopology
import Paper9.EmbedDigits
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! Every orbit relation reduces to the one universal lamp action.
Each input bit is repeated on infinitely many independent tracks, so
no finite mask can change it. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.UniversalCase
open Embed
variable {G K X : Type} [Group G] [MulAction G X] {f : X → ℕ → K}

def encode (G : Type) [Group G] [MulAction G X] (f : X → ℕ → K)
    (x : X) (u : Site G) := f (u.1⁻¹ • x) u.2.1

lemma injective (G : Type) [Group G] [MulAction G X] (h : Function.Injective f) :
    Function.Injective (encode G f) := by
  intro x y e
  apply h
  funext n
  simpa [encode] using congrFun e (1,n,0)

lemma reduces [Group K] (h : Function.Injective f) (x y : X) :
    Orbit G x y ↔ Orbit (Lamp G K) (encode G f x) (encode G f y) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨Lamp.shift g,funext fun u => ?_⟩
    simp [Lamp.act,Lamp.shift,encode,go,mul_smul]
  rintro ⟨a,e⟩
  refine ⟨a.move,h (funext fun i => ?_)⟩
  let k (n : ℕ) : Site G := (a.move⁻¹,i,n)
  have ki : Function.Injective k := fun _ _ t => congrArg (fun u => u.2.2) t
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (a.support.preimage ki.injOn).toFinset
  have z : a.mask (k n) = 1 :=
    not_ne_iff.mp fun b => hn ((a.support.preimage ki.injOn).mem_toFinset.mpr b)
  have eq := (Lamp.at_source a (encode G f x) (k n)).symm.trans (congrFun e _)
  rw [z,one_mul] at eq
  simpa [encode,k,go] using eq

lemma cont [TopologicalSpace X] [TopologicalSpace K] [ContinuousConstSMul G X]
    (c : Continuous f) : Continuous (encode G f) :=
  continuous_pi fun u => (continuous_apply u.2.1).comp (c.comp (continuous_const_smul _))

lemma meas [MeasurableSpace X] [MeasurableSpace K] [MeasurableConstSMul G X]
    (c : Measurable f) : Measurable (encode G f) :=
  Measurable.of_eval fun u => (measurable_pi_apply u.2.1).comp (c.comp (measurable_const_smul _))

lemma bit_inj (K : Type) [Nontrivial K] : ∃ b : Bool → K, Function.Injective b := by
  obtain ⟨v,w,h⟩ := exists_pair_ne K
  exact ⟨fun t => if t then v else w,by intro i j; cases i <;> cases j <;> simp [h,Ne.symm h]⟩

lemma columns [TopologicalSpace X] [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [Nontrivial K] [TopologicalSpace K] : ∃ f : X → ℕ → K, Continuous f ∧ Function.Injective f := by
  obtain ⟨U,c,s⟩ := separating_clopens X
  obtain ⟨b,h⟩ := bit_inj K
  refine ⟨fun x n => b (decide (x ∈ U n)),continuous_pi (fun n =>
    ((lc_mem (c n)).map (fun p => b (decide p))).continuous),?_⟩
  intro x y e
  by_contra ne
  obtain ⟨i,l,r⟩ := s x y ne
  have := h (congrFun e i)
  simp [l,r] at this

end Paper9.UniversalCase
