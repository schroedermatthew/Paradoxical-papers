import FiniteDeadlines.Atoms
import Mathlib.Data.Int.Interval

/-! # §5. Choose the successive periods and the sample cutoffs together -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork


def Slots (q : ℤ) := (Icc (-q) q) ×ˢ (univ : Finset (Bool × Bool))

structure Plan where
  q : ℕ → ℤ
  t : ℕ → ℕ
  positive : ∀ k, 0 < q k
  growth : ∀ k, 8*q k ≤ q (k+1)
  divides : ∀ k, q k ∣ q (k+1)
  strict : StrictMono t

structure Works (B : Plan) (μ : ℕ → ℕ → Sample Z) : Prop where
  short : ∀ k j n, j ≤ k → n < B.t k → ∀ g ∈ (μ j n).support,
    2*|g.toAdd| ≤ B.q (k+1)
  light : ∀ k j n, 1 ≤ k → j ≤ k → B.t k ≤ n → ∀ g,
    (μ j n).weight g ≤ 1/(((k:ℝ)+1)*((Slots (B.q k)).card+1))

variable (μ : ℕ → ℕ → Sample Z) (thin : ∀ j, Light (μ j))
include thin

theorem step (k : ℕ) (s : ℤ × ℕ) :
    ∃ u : ℤ × ℕ, 0 < u.1 ∧ 8*s.1 ≤ u.1 ∧ (0 < s.1 → s.1 ∣ u.1) ∧ s.2 < u.2 ∧
      (∀ j n, j ≤ k → n < s.2 → ∀ g ∈ (μ j n).support, 2*|g.toAdd| ≤ u.1) ∧
      ∀ j n, j ≤ k+1 → u.2 ≤ n → ∀ g,
        (μ j n).weight g ≤ 1/(((↑(k+1:ℕ):ℝ)+1)*((Slots u.1).card+1)) := by
  let T := (range (k+1)).biUnion fun j => (range s.2).biUnion fun n => (μ j n).support
  let R := T.sup fun g => g.toAdd.natAbs
  let d : ℤ := 8 + 2*R
  let q := (max 1 s.1)*d
  have dd : 8 ≤ d := by unfold d;omega
  have le : d ≤ q := le_mul_of_one_le_left (by omega) (le_max_left _ _)
  let ε : ℝ := 1/(((↑(k+1:ℕ):ℝ)+1)*((Slots q).card+1))
  have c := (eventually_all_finite (range (k+2)).finite_toSet).mpr
    (fun j _ => thin j ε (by unfold ε; positivity))
  obtain ⟨m,a⟩ := eventually_atTop.1 c
  refine ⟨(q,m+s.2+1),by change 0 < q;omega,?_,?_,by simp,?_,?_⟩
  · change 8*s.1 ≤ q
    calc
      _ ≤ 8 * max 1 s.1 := by gcongr; exact le_max_right _ _
      _ ≤ d * max 1 s.1 := mul_le_mul_of_nonneg_right dd (le_trans (by decide) (le_max_left _ _))
      _ = q := mul_comm _ _
  · intro h
    change s.1 ∣ q
    unfold q
    rw [max_eq_right h]
    exact dvd_mul_right _ _
  · intro j n hj hn g hg
    have mem : g ∈ T := mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨n,mem_range.mpr hn,hg⟩⟩
    have b : g.toAdd.natAbs ≤ R := le_sup (f := fun g : Z => g.toAdd.natAbs) mem
    change 2*|g.toAdd| ≤ q
    rw [← Int.natCast_natAbs]
    unfold d at le
    omega
  intro j n hj hn g
  exact a n (by change m+s.2+1 ≤ n at hn;omega) j (mem_range.mpr (by omega)) g

theorem plan : ∃ B : Plan, Works B μ := by
  choose f h using step μ thin
  let s : ℕ → ℤ × ℕ := fun k => Nat.rec (1,0) f k
  have pos (k) : 0 < (s k).1 := by
    cases k with
    | zero => exact Int.zero_lt_one
    | succ i => exact (h i (s i)).1
  let B : Plan := {
    q := fun k => (s k).1
    t := fun k => (s k).2
    positive := pos
    growth := fun k => (h k (s k)).2.1
    divides := fun k => (h k (s k)).2.2.1 (pos k)
    strict := strictMono_nat_of_lt_succ (fun k => (h k (s k)).2.2.2.1) }
  refine ⟨B,⟨fun k => (h k (s k)).2.2.2.2.1,?_⟩⟩
  rintro (_|k) j n lo
  · omega
  exact (h k (s k)).2.2.2.2.2 j n

omit thin in
theorem Plan.inc (B : Plan) : StrictMono B.q :=
  strictMono_nat_of_lt_succ fun i => by linarith [B.positive i,B.growth i]

omit thin in
theorem Plan.large (B : Plan) (n : ℕ) : (n:ℤ) < B.q n := by
  induction n with
  | zero => exact B.positive 0
  | succ i ih => have : B.q i < B.q (i+1) := B.inc (Nat.lt_succ_self i);omega

end FiniteDeadlines.Clockwork
