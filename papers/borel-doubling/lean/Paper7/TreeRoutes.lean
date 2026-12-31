import Paper7.TreeFlow
import Paper7.TreeJoint
import Paper7.GameObstruction

/-! # Paper 7, §§3.2–3.4. Summing finitely many tagged routes -/

noncomputable section
open Paper7.Threshold Paper2.EdgeGame Function
namespace Paper7.TreeGame

structure Routes (n : ℕ) (A : Type) where
  word : A → List (Palette n)
  src : A → X n → ℤ
  bit : ∀ a x, 0 ≤ src a x ∧ src a x ≤ 1
  borel : ∀ a, Measurable (src a)

namespace Routes
variable {n : ℕ} {A : Type} [Fintype A] (P : Routes n A)

def R := ∑ a, (P.word a).length
def net : Current n := fun t i x => ∑ a, flow (P.word a) (P.src a) t i x
def arrivals (x : X n) := ∑ a, ends (P.word a) (P.src a) x
def departures (x : X n) := ∑ a, P.src a x
def retained (t : ℤ) (x : X n) := ∑ a, starts (P.word a) (P.src a) t x

theorem le_R (a : A) : (P.word a).length ≤ P.R :=
  Finset.single_le_sum (f := fun a => (P.word a).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

theorem low {t : ℤ} (ht : t < -(P.R : ℤ)) (c : Palette n) (x : X n) :
    P.net t c x = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have := P.le_R a
  rw [flow_low _ _ t (by omega)]
  rfl

theorem high {t : ℤ} (ht : P.R ≤ t) (c : Palette n) (x : X n) :
    P.net t c x = P.net P.R c x := by
  apply Finset.sum_congr rfl
  intro a _
  have := P.le_R a
  rw [flow_high _ _ t P.R (by omega) (by omega)]

theorem bounded (t : ℤ) (i : Palette n) (x : X n) :
    -(P.R : ℤ) ≤ P.net t i x ∧ P.net t i x ≤ P.R := by
  unfold R net
  rw [Nat.cast_sum,← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_le_sum fun a _ => (flow_bound _ _ (P.bit a) t i x).1,
    Finset.sum_le_sum fun a _ => (flow_bound _ _ (P.bit a) t i x).2⟩

theorem measurable_net (t : ℤ) (i : Palette n) : Measurable (P.net t i) := by
  classical
  suffices h : ∀ s : Finset A,
      Measurable (fun x => ∑ a ∈ s, flow (P.word a) (P.src a) t i x) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (measurable_flow _ (P.borel a) t i).add ih

theorem equation (t : ℤ) (x : X n) :
    balance P.net t x = (if 0 ≤ t then P.arrivals x else 0) - P.retained t x := by
  unfold balance net
  rw [Finset.sum_comm, Finset.sum_comm (s := (star x).out), ← Finset.sum_sub_distrib]
  change (∑ a, balance (flow (P.word a) (P.src a)) t x) = _
  simp only [flow_balance, Finset.sum_sub_distrib, arrivals, retained]
  by_cases h : 0 ≤ t <;> simp [h]

theorem full {t : ℤ} (ht : P.R ≤ t) (x : X n) :
    balance P.net t x = P.arrivals x - P.departures x := by
  rw [P.equation,ite_eq_left (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have := P.le_R a
  exact starts_all (by omega) _ _

theorem inward (t : ℤ) (x : X n) : balance P.net t x ≤ max (P.arrivals x) 0 := by
  have hp : 0 ≤ P.retained t x := by
    apply Finset.sum_nonneg
    intro a _
    unfold starts
    split
    · exact (P.bit _ _).1
    · exact le_rfl
  rw [P.equation]
  split <;> omega

variable [NeZero n]

def game (t : ℤ) : Score (Palette n) ℕ := fun i a b => P.net t i (head i a b)

theorem measurable_game (t : ℤ) (c : Palette n) : Measurable (uncurry (P.game t c)) :=
  (P.measurable_net t c).comp (measurable_head c)

theorem simultaneous (t : ℤ) (I O : Finset (Palette n))
    (hi : I.card = n) (ho : O.card = n+1) (hd : Disjoint I O) :
    ∃ v : View (Palette n) ℕ, ∀ u, ∃ x : X n,
      (∑ i ∈ I, P.game t i (branch u i) (center v u i)) -
      (∑ i ∈ O, P.game (t-1) i (center v u i) (branch u i)) = balance P.net t x := by
  obtain ⟨v,hv⟩ := realize I O hi ho hd
  refine ⟨v,fun u => ?_⟩
  obtain ⟨x,hx,hy,hin,hout⟩ := hv u
  refine ⟨x,?_⟩
  rw [balance,hx,hy]
  congr 1
  · exact Finset.sum_congr rfl fun i h => congrArg (P.net t i) (hin i h)
  · exact Finset.sum_congr rfl fun i h => congrArg (P.net (t-1) i) (hout i h)

/-- The game obstruction for an actual finite family of Borel routes.
The input inequalities refer only to the starts and ends at rooted types. -/
theorem obstruction (k : ℕ) (ha : ∀ x, P.arrivals x ≤ k)
    (hb : ∀ x, k+1 ≤ P.departures x) : n ≤ k := by
  apply Games.cutoff_games (R := P.R) P.game P.measurable_game
    (fun t c => ⟨P.R,fun x y => P.bounded _ _ _⟩)
    (fun t ht c x y => P.low ht c _)
    (fun c => funext fun _ => funext fun _ => P.high (by omega) c _)
  intro t I O hi ho hd
  obtain ⟨v,hv⟩ := P.simultaneous t I O hi ho hd
  refine ⟨v,fun u => ?_⟩
  obtain ⟨x,hx⟩ := hv u
  rw [hx,cutoff]
  have := ha x
  split
  · have := P.inward t x
    omega
  · rw [P.full (by omega)]
    have := hb x
    omega

end Routes
end Paper7.TreeGame
