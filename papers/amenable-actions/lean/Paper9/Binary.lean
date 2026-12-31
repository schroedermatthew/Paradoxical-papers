import Mathlib.Topology.Algebra.ConstMulAction
import Paper9.Shift

/-! The binary shift and the local test of Theorem C. The definition permits
partial relations at every stage, including the one used for the test. -/

open TopologicalSpace
namespace Paper9

def ContinuouslyHyperfinite {G X : Type} [TopologicalSpace X] (act : G → X → X) : Prop :=
  ∃ R : ℕ → X → X → Prop, (∀ n, FiniteClopen act (R n)) ∧
    (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ ∃ g, act g x = y

def Binary (G : Type) [Group G] : Prop :=
  ContinuouslyHyperfinite (binaryShift (G := G))

def LocalTest (G : Type) [Group G] : Prop :=
  ∃ R : (G → Bool) → (G → Bool) → Prop, FiniteClopen binaryShift R ∧ R (ones G) (ones G)

def Universal (G : Type) [Group G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [T2Space X] [MulAction G X] [ContinuousConstSMul G X],
    ContinuouslyHyperfinite (fun g : G => fun x : X => g • x)

variable {G : Type} [Group G]

theorem Binary.localTest (h : Binary G) : LocalTest G := by
  obtain ⟨R,hR,_,he⟩ := h
  obtain ⟨n,hn⟩ := (he (ones G) (ones G)).mpr ⟨1,rfl⟩
  exact ⟨R n,hR n,hn⟩

theorem LocalTest.necessary [Countable G] (h : LocalTest G) :
    LocallyFiniteGroup G ∧ ConditionI G := by
  obtain ⟨R,f,r⟩ := h
  exact lemma10 R f r

theorem Universal.binary [Countable G] (h : Universal G) : Binary G := by
  let : MulAction G (G → Bool) :=
    { smul := binaryShift, one_smul := binaryShift_one, mul_smul := binaryShift_mul }
  let : ContinuousConstSMul G (G → Bool) := ⟨continuous_binaryShift⟩
  exact h (G → Bool)

end Paper9
