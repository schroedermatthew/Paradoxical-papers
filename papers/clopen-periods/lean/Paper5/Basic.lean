import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Periods and coinvariants

We use continuous functions to the discrete integers. As for `addOrderOf`, zero
denotes infinite order. Integer divisibility then has the convention of §1.1.
-/

namespace Paper5

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]

def pull (g : Γ) (f : C(X, ℤ)) : C(X, ℤ) :=
  ⟨fun x => f (g • x), f.continuous.comp (continuous_const_smul g)⟩

@[simp] theorem pull_apply (g : Γ) (f : C(X, ℤ)) (x : X) : pull g f x = f (g • x) := rfl

variable (Γ X) in
def differences : AddSubgroup C(X, ℤ) :=
  AddSubgroup.closure {f | ∃ (g : Γ) (h : C(X, ℤ)), f = h - pull g h}

variable (Γ X) in
abbrev Coinvariants := C(X, ℤ) ⧸ differences Γ X

variable (Γ X) in
noncomputable def period : ℕ :=
  addOrderOf (QuotientAddGroup.mk (1 : C(X, ℤ)) : Coinvariants Γ X)

/-- The integral of a locally constant function against a normalized invariant
charge. No boundedness or positivity condition is imposed. -/
structure Charge (Γ X R : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [AddCommGroup R] [One R] where
  val : C(X, ℤ) →+ R
  unit : val 1 = 1
  inv : ∀ (g : Γ) (f : C(X, ℤ)), val (pull g f) = val f

theorem sub_pull_mem (g : Γ) (f : C(X, ℤ)) : f - pull g f ∈ differences Γ X :=
  AddSubgroup.subset_closure ⟨g, f, rfl⟩

end Paper5
