import Paper6.FlowSeed
import Paper6.BaseCases
import Paper6.InsertActualModel
import Paper6.MarkActualPartialI

/-! # All initial flows on the common steps (§§4.2–4.3, 9.3)

Choose Z_d once and use that choice for every row index divisible by d.
Index k denotes the row of height k+1. -/

noncomputable section
namespace Paper6.Repair
open Classical Finset Paper1 Paper5 TopologicalSpace Paper5.Reduction Flow Flow.Graph Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {H : Subgroup Γ} {S : Finset Γ}

/-- One test space with both required periods and its initial flow. -/
structure Seed (B : Type) [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
    (S : Finset Γ) (d : ℕ) where
  Z : Type
  top : TopologicalSpace Z
  cantor : IsCantor Z
  action : MulAction Γ Z
  cont : ContinuousConstSMul Γ Z
  free : IsFreeAction Γ Z
  per : period Γ Z = d
  product : period Γ (B × Z) = d
  M : ℤ
  map : C(Z,FlowSpace S (d : ℤ) M)
  init : Initial S d M map

attribute [instance] Seed.top Seed.cantor Seed.action Seed.cont

structure Seeds (B : Type) [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
    (S : Finset Γ) where
  get : ∀ d : ℕ+, Seed B S d.val
  C : ℕ → ℕ
  cap : ∀ k, k+1 ≤ C k
  slack : ∀ k (d : ℕ+), d.val ∣ k+1 → (↑((k+1)/d.val) : ℤ) * (get d).M < C k

theorem seeds (common : Base.CommonSteps H S) (hp : Base.Preserves Γ B) :
    Nonempty (Seeds B S) := by
  have seed (d : ℕ+) : Nonempty (Seed B S d.val) := by
    obtain ⟨Z,t,c,a,u,f,p,r,M,z,i⟩ := common.on_base hp _ d.property
    exact ⟨⟨Z,t,c,a,u,f,p,r,M,z,i⟩⟩
  let z := fun d => (seed d).some
  let M := fun d : ℕ => if h : 0 < d then (z ⟨d,h⟩).M else 0
  choose C high bound using fun k : ℕ => equation10 (k+1) (Nat.succ_pos _) M
  refine ⟨⟨z,fun k => (C k).toNat,fun k => by have := high k; omega,?_⟩⟩
  intro k d hd
  have e : M d.val = (z d).M := dite_eq_left d.property
  rw [← e,Int.toNat_of_nonneg (by have := high k; omega)]
  exact bound k d.val hd

structure Data (Γ B : Type) [Group Γ] [TopologicalSpace B] [MulAction Γ B]
    [ContinuousConstSMul Γ B] where
  H : Subgroup Γ
  S : Finset Γ
  one : Ambient S
  gen : H = Subgroup.closure (S : Set Γ)
  inc : ∀ s ∈ S, s ∈ H
  init : Seeds B S
  ℓ : ℕ
  m : ℕ
  h : ℕ
  A : Graph Γ B m ℓ
  stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H
  D : Proper (S ∪ A.T.image Inv.inv)
  big : 6 < m-ℓ
  room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h
  margin : 1 < ((m-ℓ : ℕ) : ℝ) - 2*h
  large : (2*h+4)+1+h+ℓ+2 ≤ m-ℓ-h

/-- §4.2. The ceiling is independent of the eventual stack multiplier. -/
theorem data [Countable Γ] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
    [ContinuousConstSMul H B] (common : Base.CommonSteps H S)
    (none : ¬HasInvariantProbability H B) (hp : Base.Preserves Γ B) :
    Nonempty (Data Γ B) := by
  obtain ⟨init⟩ := seeds common hp
  obtain ⟨l,hl,graphs⟩ := Graph.graphs H none
  let h := ⌈(((S.card : ℝ) + 2*l + 3)/2)⌉₊
  let q := 2*h+4
  let r := q+2*h+2*l+10
  obtain ⟨A,stay⟩ := graphs r
  obtain ⟨D⟩ := metric (S ∪ A.T.image Inv.inv)
  have le := Nat.le_mul_of_pos_right r hl
  have pos : l ≤ r*l := by unfold r at *; omega
  have eq : ((S.card + r*l + l : ℕ) : ℝ) - ((r*l-l : ℕ) : ℝ) = (S.card : ℝ) + 2*l := by
    rw [Nat.cast_sub pos]
    push_cast
    ring
  have inc (s) (hs : s ∈ S) : s ∈ H := common.1.symm ▸ Subgroup.subset_closure hs
  refine ⟨⟨H,S,common.2.1,common.1,inc,init,l,r*l,h,A,stay,D,?_,?_,?_,?_⟩⟩
  · unfold r at *; omega
  · rw [eq]
    have lb : ((S.card : ℝ) + 2*l + 3)/2 ≤ h := Nat.le_ceil _
    linarith
  · have bound : 1 + 2*h < r*l-l := by unfold r at *; omega
    rw [lt_sub_iff_add_lt]
    exact_mod_cast bound
  · unfold r q at *; omega

namespace Data
variable (a : Data Γ B)

abbrev rules := a.A.rulesI a.one.symm a.H a.inc a.stay a.init.C
abbrev setup := a.A.setupI a.one.symm a.H a.inc a.stay a.D a.init.C a.big a.room
abbrev net := a.A.network a.S a.one.symm a.H a.inc a.stay
abbrev test (d : ℕ+) := B × (a.init.get d).Z
abbrev edge := Traversal Γ a.S a.m

theorem fill : Filler a.setup :=
  a.A.fillerI a.one.symm a.H a.inc a.stay a.init.C a.D a.big a.room a.init.cap a.large

theorem transport : EdgeValues.Transport a.setup :=
  a.A.transportI a.one.symm a.H a.inc a.stay a.D a.init.C a.big a.room

theorem moves : Moves a.setup :=
  a.A.counts_move a.one.symm a.H a.inc a.stay a.D

end Data
end Paper6.Repair
