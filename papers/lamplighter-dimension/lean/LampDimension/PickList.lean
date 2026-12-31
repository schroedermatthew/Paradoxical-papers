import LampDimension.Assignment
import LampDimension.TicketTest
import LampDimension.PriorityBound

/-! # §4. A single Borel assignment of priorities works at every point

We apply the block lemma on the sites, with one priority array per site.
Distinct descriptions may land at a common site, even for a free action.
The array has a separate entry for each ticket at that site. -/

open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m : ℕ} {X : Type} [MulAction W X]
  [MeasurableSpace X] [MeasurableConstSMul W X] [StandardBorelSpace X]

theorem pick_list {H M K Q : ℕ} [NeZero Q] {ε : ℝ} {I A : Finset (Frame m)}
    {B : X → Finset X} (hB : Local.Listed B) (owns : ∀ x, x ∈ B x)
    (same : ∀ x y, y ∈ B x → B y = B x)
    (count : ∀ x, ((supp A x).image B).card ≤ K) (pk : 0 < K)
    (sub : ∀ x : X, tickets H I x ⊆ tickets H A x) (hi : I.card ≤ H)
    (ha : A.card = H) (hp : 0 < H) (pos : 0 < ε) (top : ε ≤ 1/2)
    (near : (1-ε/4)*(H:ℝ) ≤ I.card) (big : 4*(H:ℝ)^2 ≤ ε*Q)
    (eq : M = Copies.copies (H*H) K ε) :
    ∃ f : X → Prio M H Q, Measurable f ∧ ∀ x, ¬Prio.bad ε (tickets H I x) (tickets H A x) f := by
  refine Local.lemma1 (prioLaw M H Q) (supp A) (readers A) B
    (fun x => Prio.bad ε (tickets H I x) (tickets H A x))
    (listed_supp A) (listed_readers A) hB (incidence A) owns same
    (fun x _ _ e => Prio.local_bad (sub x) (support_ticket x) ε e)
    (bad_meas I A ε) (Nat.mul_pos hp hp) pk
    (fun x => by simpa only [ha] using support_degree A x) count ?_
  intro x
  have hc : (tickets H A x).card = H := (tickets_card x ha.le).trans ha
  exact Prio.strict (sub x) (support_ticket x) (by rwa [hc]) pos top
    (by rwa [hc,tickets_card x hi]) (by rwa [hc]) (Nat.mul_pos hp hp) eq

#print axioms pick_list
end LampDimension.Routes
