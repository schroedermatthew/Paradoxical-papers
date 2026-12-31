import Paper9.MainStatements
import Paper9.GermResults
import Paper9.GermUnion
import Paper9.AFUnionGerms
import Paper9.AbsorbSplit
import Paper9.TowerNoBoundary
import Paper9.TowerStatements
import Paper9.SupportingClaims

/-! # The full conclusions in §§4, 6 and 7 -/

open Set TopologicalSpace Filter Topology MeasureTheory
noncomputable section
namespace Paper9.Edition
open Germ

section Local
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [ZeroDimensionalSpace X]

def CountableCharts {X : Type} [TopologicalSpace X] {E : Tame X} (A : Atlas E univ) : Prop :=
  ∃ J : Set (H X × Set X), J.Countable ∧
    (∀ a ∈ J, IsCompact a.2 ∧ IsOpen a.2 ∧ IsCompact (a.1 '' a.2) ∧
      IsOpen (a.1 '' a.2) ∧ ∀ x ∈ a.2, A.has a.1 x) ∧
    ∀ x y, E.r x y → ∃ a ∈ J, x ∈ a.2 ∧ a.1 x = y

theorem lemma6 {r : X → X → Prop} (h : TameInput r) {I : Type} [Finite I]
    (A : I → Atlas h.tame univ) :
    ∃ T : Atlas h.tame univ, T.Full ∧ (∀ i, ∃ a, Compatible (A i) T a) ∧ CountableCharts T := by
  obtain ⟨T,full,comp,_⟩ := Germ.lemma6' h A
  exact ⟨T,full,comp,compact_charts full⟩

theorem proposition7a {E D : Tame X} [E.Proper] (A : Atlas D univ)
    (le : ∀ x y, D.r x y → E.r x y) :
    ∃ B : Atlas E univ, B.Full ∧ (∀ {f x}, A.has f x → B.has f x) ∧ CountableCharts B := by
  obtain ⟨B,full,ext⟩ := Germ.proposition7a A le
  exact ⟨B,full,ext,compact_charts full⟩
end Local

theorem proposition8 {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X]
    (D : ℕ → Tame X) (inc : ∀ n x y, (D n).r x y → (D (n+1)).r x y) :
    IsAF (fun x y => ∃ n, (D n).r x y) ∧
    Nonempty (GlobalGerms (fun x y => ∃ n, (D n).r x y)) := by
  have af := Germ.proposition8 D inc
  exact ⟨af,af.germs⟩

def Realized {X : Type} [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  ∃ h : X ≃ₜ X, (∀ x y, R x y ↔ ∃ n : ℤ, (h ^ n) x = y) ∧
    ∀ x, Dense (range fun n : ℤ => (h ^ n) x)

theorem realize {X : Type} [TopologicalSpace X] {R : X → X → Prop}
    (a : SingleHomeomorphism R) (d : ∀ x, Dense {y | R x y}) : Realized R := by
  obtain ⟨h,e⟩ := a
  exact ⟨h,e,fun x => (d x).mono fun y hy => (e _ _).mp hy⟩

theorem theorem9 {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ZeroDimensionalSpace X] [FirstCountableTopology X] [PerfectSpace X] [Nonempty X]
    {R : X → X → Prop} (ha : IsAF R) (hd : ∀ x, Dense {y | R x y}) : Realized R :=
  realize (Paper9.theorem9 ha hd) hd

def ExtendsGerms {X : Type} [TopologicalSpace X] (R S : X → X → Prop) : Prop :=
  ∀ {x : X} {f g : X → X}, ContinuousAt f x → ContinuousAt g x →
    (∀ᶠ z in 𝓝 x, R z (f z)) → (∀ᶠ z in 𝓝 x, S z (g z)) →
    f x = g x → f =ᶠ[𝓝 x] g

open Absorb Tower Embed
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TotallyDisconnectedSpace X] {R E : X → X → Prop} {C : Set X}

theorem lemma12 [PerfectSpace X] [Nonempty X] (A : Exhaustion R)
    (hr : MinimalAF R) (hc : IsClosed C) (ht : Thin R C) :
    ∃ S, Split R S C ∧ ∃ B : Exhaustion S, ∀ i, ∃ k,
      B.T i ≤ A.T k ∧ ExtendsGerms (B.T i) (A.T k) := by
  obtain ⟨S,split,B,sub⟩ := lemma12_full A hr hc ht
  refine ⟨S,split,B,fun i => ?_⟩
  obtain ⟨k,e⟩ := sub i
  exact ⟨k,e,fun a b c d => (A.tower k).compatible e a b c d⟩

theorem proposition14 [PerfectSpace X] [Nonempty X]
    (hr : MinimalAF R) (he : Equivalence E) (sub : ∀ ⦃x y⦄, R x y → E x y)
    (hc : IsClosed C) (ht : Thin R C) (supp : Supported E R C)
    (emb : EmbedsE0 (fun u v : C => E u v)) : Realized E :=
  realize (Absorb.proposition14 hr he sub hc ht supp emb)
    (fun x => (hr.dense x).mono fun _ h => sub h)

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]

theorem lemma18 (a : Amenable G) (b : Boundary G X) (hr : GTower G R) (F : Finset G)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ S : X → X → Prop, GTower G S ∧ R ≤ S ∧ ExtendsGerms R S ∧ Miss S F δ := by
  obtain ⟨S,t,le,m⟩ := lemma18' a b hr F pos
  exact ⟨S,t,le,fun c d e f => t.tower.compatible le c d e f,m⟩

theorem lemma19 [Nonempty X] [PerfectSpace X] [Countable G]
    (am : Amenable G) (hm : MulAction.IsMinimal G X) (hr : GTower G R)
    (f : C(X,ℝ)) (zero : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      (∫ y, f y ∂μ) = 0) {ε : ℝ} (p : 0 < ε) :
    ∃ T : X → X → Prop, ∃ t : GTower G T, R ≤ T ∧ ExtendsGerms R T ∧
      ∀ x, |(∑ y ∈ (fin t.tower x).toFinset, f y) / (fiber T x).ncard| < ε := by
  obtain ⟨T,t,le,u⟩ := lemma19_general am hm hr f zero p
  exact ⟨T,t,le,fun c d e g => t.tower.compatible le c d e g,u⟩

end Paper9.Edition
