import Mathlib.Topology.ClopenBox
import Paper2.Paired

/-! Back and forth on the clopen algebras. -/
noncomputable section
open Classical TopologicalSpace
namespace Paper2.Pairing
open Avoidance

variable {X Y Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {μ : Set X → Q} {ν : Set Y → Q}

structure Chain (μ : Set X → Q) (ν : Set Y → Q) where
  s : ℕ → Stage μ ν
  step : ∀ n, (s (n+1)).Refines (s n)
  left : ∀ U, IsClopen U → ∃ n, (s n).Resolves U
  right : ∀ W, IsClopen W → ∃ n, (s n).flip.Resolves W

namespace Chain
variable (C : Chain μ ν)

def flip : Chain ν μ where
  s n := (C.s n).flip
  step n y x h := (C.step n x y (Eq.symm h)).symm
  left := C.right
  right := C.left

def links (x : X) (y : Y) := ∀ n, (C.s n).Related x y

theorem related [CompactSpace Y] (x : X) : ∃ y, C.links x y := by
  let t (n : ℕ) := {y | (C.s n).q y = (C.s n).p x}
  have ht (n : ℕ) : (t n).Nonempty :=
    ((C.s n).cells _).2.mp ⟨x,rfl⟩
  have hc (n : ℕ) : IsClosed (t n) := ((C.s n).hq.isClopen_fiber _).1
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n y e => (C.step n x y (Eq.symm e)).symm) ht (hc 0).isCompact hc
  exact ⟨y,fun n => Eq.symm (Set.mem_iInter.mp hy n)⟩

theorem unique [T1Space X] [ZeroDimensionalSpace X] {x z : X} {y : Y}
    (h : C.links x y) (g : C.links z y) : x = z := by
  by_contra he
  obtain ⟨U,hU,hx,hu⟩ := exists_isClopen_mem_of_isOpen isClosed_singleton.isOpen_compl
    (show x ∈ ({z} : Set X)ᶜ from he)
  obtain ⟨n,W,_,hw⟩ := C.left U hU
  exact hu ((hw z _ (g n)).mpr ((hw x _ (h n)).mp hx)) rfl

theorem continuous [ZeroDimensionalSpace Y] (f : X → Y) (h : ∀ x, C.links x (f x)) :
    Continuous f := by
  apply continuous_def.mpr
  intro A hA
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W,hw,hm,hsub⟩ := exists_isClopen_mem_of_isOpen hA (show f x ∈ A from hx)
  obtain ⟨n,U,hu,he⟩ := C.right W hw
  have hp (y : X) : f y ∈ W ↔ y ∈ U := he (f y) y (Eq.symm (h y n))
  exact ⟨U,fun y hy => hsub ((hp y).mpr hy),hu.2,(hp x).mp hm⟩

variable [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
  [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]

include C in
theorem homeomorph [AddCommMonoid Q] (hμ : ClopenValue μ) (hν : ClopenValue ν) :
    ∃ f : X ≃ₜ Y, ∀ U, IsClopen U → μ U = ν (f '' U) := by
  choose f hf using C.related
  choose g hg using C.flip.related
  have inv (y : Y) : C.links (g y) y := fun n => Eq.symm (hg y n)
  have fg (y : Y) : f (g y) = y :=
    C.flip.unique (fun n => Eq.symm (hf _ n)) (hg y)
  let e : X ≃ₜ Y := ⟨⟨f,g,fun x => C.unique (inv _) (hf x),fg⟩,
    C.continuous f hf,C.flip.continuous g hg⟩
  refine ⟨e,fun U hu => ?_⟩
  obtain ⟨n,W,hw,he⟩ := C.left U hu
  have heq : e '' U = W := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (he _ _ (hf x n)).mp hx
    · exact fun h => ⟨g y,(he _ _ (inv y n)).mpr h,fg y⟩
  rw [heq]
  exact (C.s n).matched hμ hν hu hw he

end Chain

variable [Nonempty X] [Nonempty Y] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
  [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y] [AddCommMonoid Q]
  [SecondCountableTopology X] [SecondCountableTopology Y]

/-- Clopen splitting in both directions suffices to produce a preserving
homeomorphism, including for noncancellative monoid values. -/
theorem back_and_forth (hμ : ClopenValue μ) (hν : ClopenValue ν)
    (he : μ Set.univ = ν Set.univ) (h : CanSplit μ ν) (g : CanSplit ν μ) :
    ∃ f : X ≃ₜ Y, ∀ U, IsClopen U → μ U = ν (f '' U) := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  have : Countable (Clopens Y) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨a,ha⟩ := exists_surjective_nat (Clopens X)
  obtain ⟨b,hb⟩ := exists_surjective_nat (Clopens Y)
  let s₀ : Stage μ ν :=
    ⟨Unit,fun _ => (),fun _ => (),.const (),.const (),fun i => by
      cases i
      simpa [Comparable] using he⟩
  choose next hn using fun (n : ℕ) (s : Stage μ ν) =>
    s.refine_both h g (a n).isClopen (b n).isClopen
  let s : ℕ → Stage μ ν := Nat.rec s₀ next
  have hl (U : Set X) (hu : IsClopen U) : ∃ n, (s n).Resolves U := by
    obtain ⟨n,e⟩ := ha ⟨U,hu⟩
    have H := (hn n (s n)).2.1
    rw [e] at H
    exact ⟨n+1,H⟩
  have hr (U : Set Y) (hu : IsClopen U) : ∃ n, (s n).flip.Resolves U := by
    obtain ⟨n,e⟩ := hb ⟨U,hu⟩
    have H := (hn n (s n)).2.2
    rw [e] at H
    exact ⟨n+1,H⟩
  exact Chain.homeomorph ⟨s,fun n => (hn n (s n)).1,hl,hr⟩ hμ hν

end Paper2.Pairing
