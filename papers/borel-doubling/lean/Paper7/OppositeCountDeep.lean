import Paper7.OppositeCountProbability

/-! # Paper 7, §15.2. The full count on arbitrarily late blocks -/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open scoped ENNReal Paper7.TreeGame.Fine
namespace Paper7.TreeGame
variable {n : ℕ}

namespace Meetings
variable [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t) (P : Propagation p g t d)

variable {R : ℕ} {f : X n → X n} (s : Fine.Choice n R f)

theorem full_count (hn : 2 ≤ n) (hr : 0 < R) (hi : Injective f)
    (M : Meetings μ (s.routes.net s.routes.R) g t)
    (best : ∀ x i, i ∈ (star x).out → s.crossingScore i (turn i x) ≤
      s.crossingScore (t x) (turn (t x) x))
    (k D : ℕ) (z : Ω) (hd : R ≤ D)
    (good : Full (s.routes.net s.routes.R) t D (M.vertex (k+D) z)) :
    ∃ a : ℕ, D-R ≤ a ∧ a < D ∧ ∃ A : Finset (X n), n^(D-R) ≤ R*A.card ∧
      ∀ y ∈ A, InputsBelow a (M.vertex (k+D) z) y ∧ s.Marked y := by
  have block (i : Fin (n^(D-R))) :
      Full (s.routes.net s.routes.R) t R (M.ancestor (k+R) (D-R) z i) := by
    intro y hy
    have e := (M.below_ancestor (k+R) (D-R) z i).append hy
    rw [Nat.sub_add_cancel hd,show k+R+(D-R) = k+D by omega] at e
    exact good y e
  have e := count_blocks s hn hr hi M best k (D-R) z Finset.univ (fun i _ => block i)
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_of_le hd,
    show k+R+(D-R) = k+D by omega] using e

end Meetings

namespace Fine.Choice
variable {R : ℕ} {f : X n → X n} (s : Choice n R f)

def Deep (x : X n) : Prop :=
  ∀ D ≥ R, ∀ b : ℕ, ∃ w : List (Palette n), b ≤ w.length ∧
    ∃ a : ℕ, D-R ≤ a ∧ a < D ∧ ∃ A : Finset (X n), n^(D-R) ≤ R*A.card ∧
      ∀ y ∈ A, InputsBelow a ((w.map generator).prod • x) y ∧ s.Marked y

variable [NeZero n]

theorem deep_of_late (hn : 2 ≤ n) (hr : 0 < R) (hi : Injective f)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g t : X n → Palette n}
    (M : Meetings μ (s.routes.net s.routes.R) g t)
    (best : ∀ x i, i ∈ (star x).out → s.crossingScore i (turn i x) ≤
      s.crossingScore (t x) (turn (t x) x))
    (z : Ω) (late : ∀ h b : ℕ, ∃ k ≥ b,
      Meetings.Full (s.routes.net s.routes.R) t h (M.vertex (k+h) z)) (K : ℕ) :
    s.Deep (M.vertex K z) := by
  intro D hD b
  obtain ⟨k,hk,good⟩ := late D (b+K)
  obtain ⟨w,l,e⟩ := M.along K (k+D-K) z
  refine ⟨w,by omega,?_⟩
  rw [e,show K+(k+D-K) = k+D by omega]
  exact Meetings.full_count s hn hr hi M best k D z hD good

theorem deep (hn : 2 ≤ n) (hr : 0 < R) (h : Within n R f) :
    ∃ x, s.Deep x := by
  obtain ⟨g,t,P,best⟩ := scored_propagation hn h.1 h.2.1 _ h.moves
    (complete_of_hits h.2.2.1) (s.routes.net s.routes.R) (s.routes.measurable_net _)
    (s.div_indicator h.2.1) s.crossingScore s.measurable_crossingScore
    (fun x i _ => s.crossingScore_pos i x)
  obtain ⟨Y,μ,prob,⟨M⟩⟩ := successive_meetings P
  obtain ⟨z,hz⟩ := (M.arbitrarily_late P).exists
  exact ⟨_,s.deep_of_late hn hr h.2.1 M best z hz 0⟩

end Fine.Choice
end Paper7.TreeGame
