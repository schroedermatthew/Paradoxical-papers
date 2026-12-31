import Paper9.EmbedDefs
import Paper9.Partitions
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! §8.1. Finite clopen codes for a zero-dimensional space.
A strict comparison of prefixes persists when further bits are read. -/

open Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LC (f : X → Z) : Prop := ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

theorem LC.comp {f : Y → Z} {g : X → Y} (hf : LC f) (hg : Continuous g) :
    LC (fun x => f (g x)) := fun x => hg.continuousAt.eventually (hf (g x))

omit [TopologicalSpace Y] in
theorem LC.map {f : X → Y} (hf : LC f) (g : Y → Z) :
    LC (fun x => g (f x)) := fun x => (hf x).mono fun _ e => congrArg g e

theorem LC.continuous {f : X → Y} (hf : LC f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  exact fun x => continuousAt_const.congr_of_eventuallyEq (hf x)

theorem lc_mem {U : Set X} (h : IsClopen U) : LC (fun x => x ∈ U) := by
  intro x
  by_cases hx : x ∈ U
  · exact (eventually_mem_set.mpr (h.2.mem_nhds hx)).mono (fun _ hy => propext (iff_of_true hy hx))
  · exact (eventually_mem_set.mpr (h.1.isOpen_compl.mem_nhds hx)).mono
      (fun _ hy => propext (iff_of_false hy hx))

structure Digits (X : Type) [TopologicalSpace X] where
  code : ℕ → X → ℕ
  lc : ∀ n, LC (code n)
  finite : ∀ n, (Set.range (code n)).Finite
  persist : ∀ {n m x y}, n ≤ m → code n x < code n y → code m x < code m y
  sep : ∀ x y, (∀ n, code n x = code n y) → x = y

def bits (U : ℕ → Set X) : ℕ → X → ℕ
  | 0, _ => 0
  | n+1, x => 2 * bits U n x + if x ∈ U n then 1 else 0

def digits (X : Type) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [T2Space X] : Digits X := by
  let U := (separating_clopens X).choose
  have hs := (separating_clopens X).choose_spec
  change (∀ i, IsClopen (U i)) ∧ _ at hs
  refine ⟨bits U,?_,?_,?_,?_⟩
  · intro n
    induction n with
    | zero => intro x; exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      intro x
      filter_upwards [ih x,lc_mem (hs.1 n) x] with y hy he
      rw [bits,bits,hy,he]
  · intro n
    induction n with
    | zero => exact (Set.finite_singleton 0).subset (by rintro _ ⟨x,rfl⟩; rfl)
    | succ n ih =>
      refine ((ih.image (fun a => 2*a+1)).union (ih.image (fun a => 2*a+0))).subset ?_
      rintro _ ⟨x,rfl⟩
      rw [bits]
      split
      · exact Or.inl ⟨_,Set.mem_range_self x,rfl⟩
      · exact Or.inr ⟨_,Set.mem_range_self x,rfl⟩
  · intro n m x y h he
    induction h with
    | refl => exact he
    | step _ ih => rw [bits,bits]; split_ifs <;> omega
  · intro x y he
    by_contra hne
    obtain ⟨i,hx,hy⟩ := hs.2 x y hne
    have e := he (i+1)
    simp only [bits,he i,show x ∈ U i from hx,show y ∉ U i from hy,ite_true,ite_false] at e
    omega

namespace Digits
variable (d : Digits X)

theorem back {n m : ℕ} {x y : X} (h : n ≤ m) (e : d.code m x = d.code m y) :
    d.code n x = d.code n y := by
  rcases lt_trichotomy (d.code n x) (d.code n y) with a|a|a
  · exact ((d.persist h a).ne e).elim
  · exact a
  · exact ((d.persist h a).ne e.symm).elim

theorem separate {x y : X} (h : x ≠ y) : ∀ᶠ m in atTop, d.code m x ≠ d.code m y := by
  obtain ⟨n,hn⟩ := not_forall.mp (mt (d.sep x y) h)
  exact (eventually_ge_atTop n).mono fun _ he e => hn (d.back he e)

theorem before (x y : X) : (∀ n, d.code n x ≤ d.code n y) ∨
    (∀ᶠ m in atTop, d.code m y < d.code m x) := by
  by_cases h : ∀ n, d.code n x ≤ d.code n y
  · exact Or.inl h
  obtain ⟨n,hn⟩ := not_forall.mp h
  exact Or.inr ((eventually_ge_atTop n).mono fun _ e => d.persist e (lt_of_not_ge hn))

end Digits
end Paper9.Embed
