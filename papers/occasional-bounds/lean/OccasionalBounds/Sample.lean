import OccasionalBounds.Restrict
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! # §5. A finite probability and its maximizing cell on the full action -/

open Set Filter
open scoped Classical
noncomputable section
namespace OccasionalBounds

/-- Finite address list with real weights. Multiple addresses can give the same point. -/
structure Sample (G : Type) where
  n : ℕ
  move : Fin (n+1) → G
  w : Fin (n+1) → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {G X : Type} [Group G] [MulAction G X]

namespace Sample
variable (u : Sample G)

def mass (A : G → Prop) : ℝ := ∑ i, if A (u.move i) then u.w i else 0

def cell (K : Setoid X) (x z : X) : ℝ := u.mass fun g => K.r z (g • x)

theorem bounds (K : Setoid X) (x z : X) : 0 ≤ u.cell K x z ∧ u.cell K x z ≤ 1 := by
  unfold cell mass
  constructor
  · exact Finset.sum_nonneg fun i _ => by split; exacts [u.pos i,le_rfl]
  · rw [← u.total]
    exact Finset.sum_le_sum fun i _ => by split; exacts [le_rfl,u.pos i]

def index (i : ℕ) : Fin (u.n+1) := if h : i < u.n+1 then ⟨i,h⟩ else 0

def best (K : Setoid X) (i : ℕ) (x : X) :=
  ∀ k, u.cell K x (u.move k • x) ≤ u.cell K x (u.move (u.index i) • x)

theorem available (K : Setoid X) (x : X) : ∃ i, u.best K i x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => u.cell K x (u.move i • x)) Finset.univ_nonempty
  exact ⟨i,fun k => by simpa [index,i.isLt] using hi k (Finset.mem_univ _)⟩

/-- Choose the first maximizing address, on the entire space. -/
def pick (K : Setoid X) (x : X) := u.move (u.index (Nat.find (u.available K x))) • x

def peak (K : Setoid X) (x : X) : ℝ := u.cell K x (u.pick K x)

theorem maximal (K : Setoid X) (x z : X) : u.cell K x z ≤ u.peak K x := by
  by_cases h : ∃ i, K.r z (u.move i • x)
  · obtain ⟨i,hi⟩ := h
    have e : u.cell K x z = u.cell K x (u.move i • x) := by
      unfold cell
      congr 1
      funext g
      exact propext ⟨K.trans (K.symm hi), K.trans hi⟩
    rw [e]
    exact Nat.find_spec (u.available K x) i
  · push Not at h
    have hz : u.cell K x z = 0 := by simp [cell,mass,h]
    rw [hz]
    exact (u.bounds K x _).1

theorem finite_preimage (K : Setoid X) {A : Set X} (h : A.Finite) :
    (u.pick K ⁻¹' A).Finite := by
  apply (finite_iUnion fun i => h.preimage (MulAction.injective (u.move i)).injOn).subset
  intro x hx
  exact mem_iUnion.mpr ⟨u.index (Nat.find (u.available K x)),hx⟩

variable [MeasurableSpace X] (act : ∀ g : G, Measurable (fun x : X => g • x))
  {K : Setoid X} (hf : Hyperfinite K)
include act hf

theorem measurable_cell {f : X → X} (m : Measurable f) :
    Measurable fun x => u.cell K x (f x) := by
  obtain ⟨H,hH⟩ := hf
  have test : Measurable fun a : X × X => K.r a.1 a.2 := by
    simp_rw [hH]
    exact Measurable.exists fun i => (H.stage i).test
  unfold cell mass
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (test.comp (m.prodMk (act (u.move i)))).setOf measurable_const measurable_const

theorem measurable_pick : Measurable (u.pick K) := by
  apply Measurable.find (f := fun i x => u.move (u.index i) • x)
    (p := u.best K) (fun i => act _) _ (u.available K)
  exact fun i => (Measurable.forall fun k =>
    (measurableSet_le (u.measurable_cell act hf (act (u.move k)))
      (u.measurable_cell act hf (act (u.move (u.index i))))).mem).setOf

theorem measurable_peak : Measurable (u.peak K) :=
  u.measurable_cell act hf (u.measurable_pick act hf)
end Sample

/-- Uniform over subsets for each fixed right translation. -/
def RightReiter (μ : ℕ → Sample G) : Prop :=
  ∀ h : G, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ A : G → Prop,
    |(μ j).mass (fun g => A (g*h)) - (μ j).mass A| < ε

end OccasionalBounds
