import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
Appendix A.3. A fixed move alphabet can code a finite round using natural
numbers. The hypotheses on the score and on the view of the opposite half
are explicit. Martin supplies threshold determinacy via Determinacy.
-/
noncomputable section
open Classical
namespace Paper2.EdgeGame
variable {K M J : Type*}

abbrev Play (M : Type*) := ℕ → M
abbrev First (M : Type*) := (r : ℕ) → (Fin r → M) → M
abbrev Second (M : Type*) := (r : ℕ) → (Fin (r+1) → M) → M

def before (u : Play M) (r : ℕ) (j : Fin r) : M := u j

def againstSecond (σ : First M) (b : Play M) : Play M :=
  fun r => σ r (before b r)

def againstFirst (τ : Second M) (a : Play M) : Play M :=
  fun r => τ r (before a (r+1))

/-- A family of exterior replies can be played simultaneously if every
reply for round r needs only completed rounds strictly before r. -/
theorem simultaneous (F : (r : ℕ) → (Fin r → J → M) → J → M) :
    ∃ u : Play (J → M), ∀ r, u r = F r (before u r) := by
  let step := fun r (prev : ∀ j : ℕ, j < r → J → M) => F r (fun i => prev i.1 i.2)
  exact ⟨Nat.lt_wfRel.wf.fix step,fun r => WellFounded.fix_eq _ _ _⟩

abbrev Score (K M : Type*) := K → Play M → Play M → ℤ
variable (p : Score K M) (k : ℕ)

def Lower (e : K) (z : ℤ) := ∃ σ : First M, ∀ b, z ≤ p e (againstSecond σ b) b
def Upper (e : K) (z : ℤ) := ∃ τ : Second M, ∀ a, p e a (againstFirst τ a) ≤ z

theorem compatibility (σ : First M) (τ : Second M) :
    ∃ a b, a = againstSecond σ b ∧ b = againstFirst τ a := by
  let F := fun (r : ℕ) (u : Fin r → Unit → M) (_ : Unit) =>
    τ r (fun j => σ j.val (fun i => u ⟨i.val,by omega⟩ ()))
  obtain ⟨u,hu⟩ := simultaneous F
  let b := fun r => u r ()
  refine ⟨againstSecond σ b,b,rfl,?_⟩
  funext r
  exact congrFun (hu r) ()

theorem lower_le_upper {e : K} {x y : ℤ} (hl : Lower p e x) (hu : Upper p e y) : x ≤ y := by
  obtain ⟨σ,hσ⟩ := hl
  obtain ⟨τ,hτ⟩ := hu
  obtain ⟨a,b,ha,hb⟩ := compatibility σ τ
  have h := hσ b
  rw [← ha] at h
  have t := hτ a
  rw [← hb] at t
  exact h.trans t

structure Conditions : Prop where
  nonneg : ∀ e, Lower p e 0
  bounded : ∀ e, Upper p e k
  determined : ∀ e (m : ℕ), m < k → Lower p e (m+1) ∨ Upper p e m

theorem values (h : Conditions p k) :
    ∃ v : K → ℕ, ∀ e, v e ≤ k ∧ Lower p e (v e) ∧ Upper p e (v e) := by
  suffices ∀ e, ∃ n : ℕ, n ≤ k ∧ Lower p e n ∧ Upper p e n from Classical.axiomOfChoice this
  intro e
  let s : Finset ℕ := (Finset.range (k+1)).filter fun n : ℕ => Lower p e (↑n)
  have hs : s.Nonempty := ⟨0,by simp [s,h.nonneg]⟩
  let n : ℕ := s.max' hs
  obtain ⟨hn,hl⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  have hm : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  refine ⟨n,hm,hl,?_⟩
  rcases hm.eq_or_lt with he | ht
  · rw [he]; exact h.bounded _
  rcases h.determined e n ht with hl' | hu
  · have : n+1 ≤ n := Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by push_cast; exact hl'⟩)
    omega
  · exact hu


/-- At a center, the move seen at depth r of the central half depends only
on the other branches at depths strictly below r. -/
abbrev View (J M : Type*) := J → (r : ℕ) → (Fin r → J → M) → M

def center (c : View J M) (u : Play (J → M)) (i : J) : Play M :=
  fun r => c i r (before u r)

def branch (u : Play (J → M)) (i : J) : Play M := fun r => u r i

theorem join_first (c : View J M) (σ : J → First M) :
    ∃ u, ∀ i, branch u i = againstSecond (σ i) (center c u i) := by
  let F := fun (r : ℕ) (t : Fin r → J → M) (i : J) =>
    σ i r (fun j => c i j.val (fun l => t ⟨l.val,by omega⟩))
  obtain ⟨u,hu⟩ := simultaneous F
  exact ⟨u,fun i => funext fun r => congrFun (hu r) i⟩

theorem join_second (c : View J M) (τ : J → Second M) :
    ∃ u, ∀ i, branch u i = againstFirst (τ i) (center c u i) := by
  let F := fun (r : ℕ) (t : Fin r → J → M) (i : J) =>
    τ i r (fun j => c i j.val (fun l => t ⟨l.val,by omega⟩))
  obtain ⟨u,hu⟩ := simultaneous F
  exact ⟨u,fun i => funext fun r => congrFun (hu r) i⟩

variable [Fintype J]

def lowerStar (e : J → K) (c : View J M) (b : ℤ) : Prop :=
  ∀ u, let score := fun i => p (e i) (center c u i) (branch u i)
       (∃ i, k < score i) ∨ b ≤ ∑ i, score i

def upperStar (e : J → K) (c : View J M) (b : ℤ) : Prop :=
  ∀ u, let score := fun i => p (e i) (branch u i) (center c u i)
       (∃ i, score i < 0) ∨ (∑ i, score i) ≤ b

/-- The same table works simultaneously for all centers of either orientation.
At a nonrigid center a distinguished edge has a score outside [0,k]. -/
theorem bounds_of_values {v : K → ℕ}
    (hv : ∀ a, v a ≤ k ∧ Lower p a (v a) ∧ Upper p a (v a)) :
      (∀ (e : J → K) c b, lowerStar p k e c b → b ≤ ∑ i, (v (e i) : ℤ)) ∧
      (∀ (e : J → K) c b, upperStar p e c b → (∑ i, (v (e i) : ℤ)) ≤ b) := by
  constructor
  · intro e c b hb
    choose τ ht using fun i => (hv (e i)).2.2
    obtain ⟨u,hu⟩ := join_second c τ
    have hle (i : J) : p (e i) (center c u i) (branch u i) ≤ v (e i) := by
      rw [hu]
      exact ht i _
    rcases hb u with ⟨i,hi⟩ | hl
    · exact (not_lt_of_ge ((hle i).trans (by exact_mod_cast (hv (e i)).1)) hi).elim
    · exact hl.trans (Finset.sum_le_sum fun i _ => hle i)
  · intro e c b hb
    choose σ hs using fun i => (hv (e i)).2.1
    obtain ⟨u,hu⟩ := join_first c σ
    have hge (i : J) : (v (e i) : ℤ) ≤ p (e i) (branch u i) (center c u i) := by
      rw [hu]
      exact hs i _
    rcases hb u with ⟨i,hi⟩ | hl
    · exact (not_lt_of_ge ((Int.natCast_nonneg _).trans (hge i)) hi).elim
    · exact (Finset.sum_le_sum fun i _ => hge i).trans hl

theorem table (h : Conditions p k) :
    ∃ v : K → ℕ, (∀ a, v a ≤ k ∧ Lower p a (v a) ∧ Upper p a (v a)) ∧
      (∀ (e : J → K) c b, lowerStar p k e c b → b ≤ ∑ i, (v (e i) : ℤ)) ∧
      (∀ (e : J → K) c b, upperStar p e c b → (∑ i, (v (e i) : ℤ)) ≤ b) := by
  obtain ⟨v,hv⟩ := values p k h
  exact ⟨v,hv,bounds_of_values p k hv⟩

end Paper2.EdgeGame
