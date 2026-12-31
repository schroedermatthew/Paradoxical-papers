import FiniteDeadlines.Gluing
import FiniteDeadlines.TheoremB
import FiniteDeadlines.Probability

/-! # §§3.3–3.4. The two shift values and simultaneous failure on a residual set -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open Topology Binary

variable {G : Type*} [Group G] [Countable G] [Infinite G]

theorem cover (Y : ℕ → Set (part G)) (all : ∀ x, ∃ n, x ∈ Y n) :
    ∃ n, ¬ IsMeagre (Y n) := by
  by_contra! bad
  have h : ∀ᶠ x in residual (part G), ∀ n, x ∉ Y n :=
    eventually_countable_forall.mpr bad
  obtain ⟨x,hx⟩ := (dense_of_mem_residual h).nonempty
  obtain ⟨n,hn⟩ := all x
  exact hx n hn

theorem necessary (B : Balls G) {d : ℕ} (h : DimensionLE B (part G) d) :
    AsdimGroup B d := by
  obtain ⟨Y,dim,cov⟩ := h
  obtain ⟨n,hn⟩ := cover Y cov
  exact lemma3_shift (dim n).1 hn (dim n).asdim

theorem rank {m : ℕ} [NeZero m] (B : Balls (Grid m)) :
    AsdimB B (Set.univ : Set (part (Grid m))) m ∧
    dimensionValue B (part (Grid m)) = 1/((m:ℝ)+1) ∧ optimal B = 1/((m:ℝ)+1) := by
  have u := borel (X := part (Grid m)) B Binary.free
  have v : DimensionLE B (part (Grid m)) m := ⟨fun _ => Set.univ,fun _ => u,fun _ => ⟨0,trivial⟩⟩
  have h : ∃ d, DimensionLE B (part (Grid m)) d := ⟨m,v⟩
  have g : ∃ d, AsdimGroup B d := ⟨m,upper B⟩
  have a := le_antisymm (Nat.find_min' h v) (lower B (grid m) (necessary B (Nat.find_spec h)))
  have b := le_antisymm (Nat.find_min' g (upper B)) (lower B (grid m) (Nat.find_spec g))
  exact ⟨u,by rw [dimensionValue,dite_eq_left h,a],by rw [optimal,dite_eq_left g,b]⟩

/-- Example 4. One increasing sequence realizes the optimum in (4) for the entire list. -/
theorem example4 {m : ℕ} [NeZero m] (B : Balls (Grid m)) (μ : ℕ → ℕ → Sample (Grid m))
    (r : ∀ j, Reiter (μ j)) :
    ∃ P : ℕ → Setoid (part (Grid m)), Tower (Grid m) P ∧ (∀ n, Admissible (Grid m) (P n)) ∧
      ∀ a q, value q (μ a) (fun _ => P) = 1/((m:ℝ)+1) ∧
        ∀ L : ℕ → ℕ → Setoid (part (Grid m)), (∀ j n, Admissible (Grid m) (L j n)) →
          value q (μ a) L ≤ 1/((m:ℝ)+1) := by
  obtain ⟨P,t,u,h⟩ := theoremA (X := part (Grid m)) B r
  refine ⟨P,t,u,fun a q => ?_⟩
  have e := (h a q).1.trans (rank B).2.1
  exact ⟨e,fun L adm => ((h a q).2 L adm).trans_eq e⟩

def Failure (G : Type*) [Group G] [Countable G] :=
  ∀ (μ : ℕ → ℕ → Sample G), (∀ j, Reiter (μ j)) →
  ∀ (P : ℕ → ℕ → Setoid (part G)), (∀ j i, Admissible G (P j i)) →
  ∀ (t : ℕ → ℕ → part G → ℕ), (∀ j n, Measurable (t j n)) →
    (∀ j n (g : G) x, t j n (g • x) = t j n x) →
    ∃ S : Set (part G), MeasurableSet S ∧ S ∈ residual (part G) ∧ StableSet G S ∧
      ∀ x ∈ S, ∀ j q, entry q (μ j) (fun n => P j (t j n x)) x = 0

structure ZeroShift (B : Balls G) : Prop where
  group : ¬ ∃ d, AsdimGroup B d
  impossible : ¬ ∃ Y : ℕ → Set (part G), (∀ i, ∃ d, AsdimB B (Y i) d) ∧ ∀ x, ∃ i, x ∈ Y i
  zero : dimensionValue B (part G) = 0
  generic : optimal B = 0
  every : ∀ μ : ℕ → Sample G, Reiter μ → ∀ L : ℕ → ℕ → Setoid (part G),
    (∀ j n, Admissible G (L j n)) → ∀ q, value q μ L = 0
  failure : Failure G

theorem unbounded (B : Balls G) (f : ∀ m, Copy m G) : ZeroShift B := by
  have no : ¬ ∃ d, AsdimGroup B d := by
    rintro ⟨d,h⟩
    exact (Nat.not_succ_le_self d) (lower B (f (d+1)) h)
  have miss : ¬ ∃ d, DimensionLE B (part G) d := fun ⟨d,h⟩ => no ⟨d,necessary B h⟩
  have gen : optimal B = 0 := by simp [optimal,no]
  refine ⟨no,?_,by simp [dimensionValue,miss],gen,fun _ h _ adm q =>
    theoremA_infinite B h adm q miss,?_⟩
  · rintro ⟨Y,dim,cov⟩
    obtain ⟨n,hn⟩ := cover Y cov
    obtain ⟨d,h⟩ := dim n
    exact no ⟨d,lemma3_shift h.1 hn h.asdim⟩
  intro μ h P adm t mt inv
  obtain ⟨S,b,c,s,ok⟩ := theoremB_upper_shift B μ h P adm t mt inv
  exact ⟨S,b,c,s,fun x hx j q => le_antisymm ((ok x hx j q).trans_eq gen) (entry_range ..).1⟩

theorem example5 (A : Balls Direct) (B : Balls W) : ZeroShift A ∧ ZeroShift B :=
  ⟨unbounded A direct,unbounded B lamp⟩

open MeasureTheory

omit [Infinite G] in
/-- §3.4. The very same schedule has full capture almost everywhere
for every prescribed probability, and both lower limits zero on a residual set. -/
theorem contrast (h : Failure G) {P : ℕ → Setoid (part G)}
    (t : Tower G P) (ex : Exhausts G P) (adm : ∀ n, Admissible G (P n))
    (μ : ℕ → Sample G) (r : Reiter μ)
    (ν : ℕ → Measure (part G)) [∀ i, IsProbabilityMeasure (ν i)] :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, 0 < u n) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∀ᶠ n in atTop, Captures (P (u n)) (μ n).support x ∧
        (μ n).M (P (u n)) x = 1 ∧ (μ n).Q (P (u n)) x = 1) ∧
      ∃ S : Set (part G), MeasurableSet S ∧ S ∈ residual (part G) ∧ StableSet G S ∧
        ∀ x ∈ S, ∀ q, entry q μ (fun n => P (u n)) x = 0 := by
  obtain ⟨u,m,b,all⟩ := countable_fixed_schedule t ex μ ν
  obtain ⟨S,ms,c,s,ok⟩ := h (fun _ => μ) (fun _ => r) (fun _ => P) (fun _ => adm)
    (fun _ n _ => u n) (fun _ _ => measurable_const) (fun _ _ _ _ => rfl)
  exact ⟨u,m,b,all,S,ms,c,s,fun x hx => ok x hx 0⟩

end Lattice
end FiniteDeadlines
