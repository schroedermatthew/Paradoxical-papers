import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Clopen
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! §2.1. Finite stacks. Include permutations of the sheets in G.
The instructions on each row are locally constant. Only their values
on the source enter the two requirements. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B C : Set X} {I J L : Type}

structure Packing (G : Type) [Group G] [MulAction G X]
    (A B : Set X) (I J : Type) where
  step : I → X → G × J
  lc : ∀ i, IsLocallyConstant (step i)
  into : ∀ i x, x ∈ A → (step i x).1 • x ∈ B
  inj : ∀ i j x y, x ∈ A → y ∈ A → (step i x).2 = (step j y).2 →
    (step i x).1 • x = (step j y).1 • y → i = j ∧ x = y

def Fits (G : Type) [Group G] [MulAction G X] (A B : Set X) (m n : ℕ) :=
  Nonempty (Packing G A B (Fin m) (Fin n))

lemma test (h : IsClopen A) : IsLocallyConstant (fun x => x ∈ A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ A
  · filter_upwards [h.2.mem_nhds hx] with y hy
    exact propext (iff_of_true hy hx)
  filter_upwards [h.1.isOpen_compl.mem_nhds hx] with y hy
  exact propext (iff_of_false hy hx)

lemma closed_test {p : X → Prop} (h : IsLocallyConstant p) : IsClopen {x | p x} := by
  simpa using h.isClopen_fiber True

lemma vector {ι Z : Type} [Finite ι] (f : X → ι → Z)
    (h : ∀ i, IsLocallyConstant fun x => f x i) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun x => (eventually_all.mpr (fun i => (h i).eventually_eq x)).mono
    (fun _ h => funext h)

lemma branch {ι Z : Type} {i : X → ι} (hi : IsLocallyConstant i)
    {f : ι → X → Z} (hf : ∀ j, IsLocallyConstant (f j)) :
    IsLocallyConstant fun x => f (i x) x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [hi.eventually_eq x, (hf (i x)).eventually_eq x] with y h e
  rw [h,e]

lemma pick {ι : Type} [Nonempty ι] (p : X → ι → Prop) (h : IsLocallyConstant p) :
    ∃ f : X → ι, IsLocallyConstant f ∧ ∀ x, (∃ i, p x i) → p x (f x) := by
  let r (P : ι → Prop) := if he : ∃ i, P i then he.choose else Classical.arbitrary ι
  exact ⟨_, h.comp r,fun x he => by change p x (r (p x)); unfold r; rw [dite_eq_left he]; exact he.choose_spec⟩

variable [ContinuousConstSMul G X]
lemma move {g : X → G} (hg : IsLocallyConstant g) : Continuous (fun x => g x • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuous_const_smul (g x)).continuousAt.congr
    ((hg.eventually_eq x).mono fun y hy => congrArg (· • y) hy.symm)

end Paper9.Cut
