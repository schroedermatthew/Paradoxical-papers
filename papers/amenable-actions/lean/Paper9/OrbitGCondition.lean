import Paper9.OrbitGQuotient
import Paper9.OrbitGSection
import Paper9.OrbitGStabilizer

/-! Proposition 31 and Corollary 32 starting at the original hypothesis (N). -/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper9.OrbitG
open Absorb Embed

variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X]

structure Series (G : Type) [Group G] where
  D : ℕ → Subgroup G
  inc : Monotone D
  cover : ∀ g, ∃ n, g ∈ D n
  K : ∀ n, Subgroup (D n)
  normal : ∀ n, (K n).Normal
  fin : ∀ n, Finite (K n)
  up : Monotone (fun n => (K n).map (D n).subtype)

def ConditionN (G X : Type) [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X] :=
  ∃ p : Series G, ∀ i, NullOrbit (p.D i) X (p.K i)

namespace Series
variable (p : Series G)

def chain : Chain G where
  D := fun i => Nat.casesOn (motive := fun _ => Subgroup G) i ⊥ p.D
  N := fun i => Nat.casesOn (motive := fun _ => Subgroup G) i ⊥ (fun n => (p.K n).map (p.D n).subtype)
  d0 := rfl
  n0 := rfl
  dm := monotone_nat_of_le_succ (by
    intro i
    cases i with
    | zero => exact bot_le
    | succ n => exact p.inc (Nat.le_succ n))
  nm := monotone_nat_of_le_succ (by
    intro i
    cases i with
    | zero => exact bot_le
    | succ n => exact p.up (Nat.le_succ n))
  finite := by
    intro i
    cases i with
    | zero => exact finite_singleton 1
    | succ n =>
      have := p.fin n
      exact (Set.toFinite (p.K n : Set (p.D n))).image (p.D n).subtype
  normal := by
    intro i
    cases i with
    | zero =>
      change NormalIn (⊥ : Subgroup G) ⊥
      exact ⟨le_rfl,fun k _ a h => Subgroup.Normal.conj_mem _ h _⟩
    | succ n =>
      have := p.normal n
      refine ⟨?_,?_⟩
      · rintro _ ⟨u,hu,rfl⟩
        exact u.property
      rintro g hg _ ⟨u,hu,rfl⟩
      exact ⟨_,Subgroup.Normal.conj_mem u hu (⟨g,hg⟩ : p.D n),rfl⟩
  exhaust := by
    intro g
    obtain ⟨i,a⟩ := p.cover g
    exact ⟨i+1,a⟩

theorem chain_null (h : ∀ i, NullOrbit (p.D i) X (p.K i)) :
    NullFix p.chain X := by
  intro μ hp hi n u hu nu
  cases n with
  | zero => exact (nu hu).elim
  | succ n =>
    have inv : SMulInvariantMeasure (p.D n) X μ :=
      ⟨fun g _ _ => measure_preimage_smul μ g.val _⟩
    let g : p.D n := ⟨u,hu⟩
    have ng : g ∉ p.K n := fun a => nu ⟨g,a,rfl⟩
    refine measure_mono_null ?_ (h n μ hp inv g ng)
    intro x hx
    exact ⟨1,(p.K n).one_mem,(one_smul _ _).trans (Eq.symm hx)⟩

theorem chain_approx [Countable G] [CompactSpace X] [Nonempty X] [TotallyDisconnectedSpace X]
    [BorelSpace X] [ContinuousConstSMul G X]
    (a : Amenable G) (h : ∀ i, NullOrbit (p.D i) X (p.K i)) :
    ∀ i, Approx X (p.chain.D (i+1)) (p.chain.N (i+1)) := by
  intro i
  have := p.fin i
  have := p.normal i
  exact approx_kernel _ (p.K i) (amenable_section a _ _ (QuotientGroup.mk'_surjective _)) (h i)

end Series

variable [Countable G] [CompactSpace X] [Nonempty X] [TotallyDisconnectedSpace X]
  [PerfectSpace X] [BorelSpace X] [ContinuousConstSMul G X]

theorem proposition31N (a : Amenable G) (hm : MulAction.IsMinimal G X) (h : ConditionN G X) :
    ∃ R : X → X → Prop, MinimalAF R ∧ R ≤ Orbit G ∧
      ∃ C, IsClosed C ∧ Thin R C ∧ Supported (Orbit G) R C := by
  obtain ⟨p,h⟩ := h
  exact proposition31 hm (p.chain_null h) (p.chain_approx a h)

theorem corollary32N (a : Amenable G) (hm : MulAction.IsMinimal G X) (h : ConditionN G X) :
    SingleHomeomorphism (Orbit G (X := X)) ↔ EmbedsE0 (Orbit G (X := X)) := by
  obtain ⟨p,h⟩ := h
  exact corollary32 hm (p.chain_null h) (p.chain_approx a h)

end Paper9.OrbitG
