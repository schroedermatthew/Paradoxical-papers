import OccasionalBounds.Statements
import OccasionalBounds.Orbit
import OccasionalBounds.Heavy
import OccasionalBounds.Trim
import OccasionalBounds.Glue

/-! # §5. Positive capture by countably many hyperfinite subrelations -/

open Set Filter
open scoped Classical
noncomputable section
namespace OccasionalBounds

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    {E K : Setoid X} {μ : ℕ → Sample G} (act : ∀ g : G, Measurable (fun x : X => g • x))
    (orb : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y)
include act orb

/-- On a fixed Borel piece choose a single q, then choose the sample time
for each radius. The estimate uses masses on the full action. -/
theorem piece_product (D : Listing E) (B : Geometry E)
    (moves : ∀ r, ∃ T : Finset G, ∀ x y, y ∈ B.W r x → ∃ g ∈ T, g • x = y)
    (h : RightReiter μ) (sub : ∀ x y, K.r x y → E.r x y) (hf : Hyperfinite K)
    {β : ℝ} (pos : 0 < β) (N : ℕ) : ProductConclusion (restrict E (piece μ K β N)) := by
  let Y := piece μ K β N
  have m : Measurable Y := measurable_piece act hf _ _
  let A := D.restrictTo Y m
  let C := B.restrictTo Y m
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
  let q := k+1
  have hq : 0 < q := Nat.succ_pos _
  have small : 1 / ((q : ℝ)+1) < β := by
    apply lt_of_le_of_lt _ hk
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.le_succ k)) _
  apply ball_product A C
  apply ballCondition_of_local A C q hq
  intro r
  obtain ⟨T,ht⟩ := moves (r+1)
  obtain ⟨j,late,good⟩ := ((eventually_ge_atTop N).and (T.finite_toSet.eventually_all.mpr
    (fun g _ => h.transport K g (sub_pos.mpr small)))).exists
  let u := μ j
  let f := u.pick K
  have rel (x : X) : E.r x (f x) := (orb x _).mpr ⟨_,rfl⟩
  refine ⟨restrict (K.comap f) Y,?_,pullback_hyperfinite hf f (u.measurable_pick act hf)
    (fun _ e => u.finite_preimage K e) Y m,?_⟩
  · exact fun x y e =>
      ⟨E.trans (rel x) (E.trans (sub _ _ e.1) (E.symm (rel y))),e.2⟩
  intro x z hz
  by_cases hx : Y x
  · have hy (i) : Y (z i) := ((hz i).2.2).elim (fun e => e ▸ hx) And.right
    have mass (i) : 1 / ((q : ℝ)+1) < u.cell K x (f (z i)) := by
      obtain ⟨g,hg,e⟩ := ht x (z i) (hz i).1
      have diff := good g hg x (f (z i))
      rw [e] at diff
      have ge : β ≤ (μ j).cell K (z i) (f (z i)) := hy i j late
      change _ < (μ j).cell K x (f (z i))
      linarith
    obtain ⟨i,l,ne,pair⟩ := u.heavy K x q (fun i => f (z i)) mass
    exact ⟨i,l,ne,pair,Or.inr ⟨hy i,hy l⟩⟩
  · have eq (i) : x = z i := ((hz i).2.2).resolve_right (fun e => hx e.1)
    let i : Fin (q+1) := ⟨0,by omega⟩
    let l : Fin (q+1) := ⟨1,by omega⟩
    have e := (eq i).symm.trans (eq l)
    exact ⟨i,l,by simp [i,l],by rw [e]⟩

/-- Corollary 3. Positivity at some base point for some i on each orbit
gives both conclusions. No listing or metric is assumed for the action. -/
theorem corollary3 [Countable G] (h : RightReiter μ) (K : ℕ → Setoid X)
    (sub : ∀ i x y, (K i).r x y → E.r x y) (hf : ∀ i, Hyperfinite (K i))
    (cap : Capture μ E K) : ProductConclusion E ∧ (NonDomination E → Hyperfinite E) := by
  obtain ⟨D,fib,B,moves⟩ := orbit_geometry act orb
  let : Nonempty PieceIndex := ⟨(0,⟨1,by simp⟩,0)⟩
  obtain ⟨idx,onto⟩ := exists_surjective_nat PieceIndex
  let Y (n : ℕ) := piece μ (K (idx n).1) (idx n).2.1.val (idx n).2.2
  have m (n) : Measurable (Y n) := measurable_piece act (hf _) _ _
  have cov (x) : ∃ n, Y n x := by
    obtain ⟨i,hi⟩ := cover_pieces orb h cap x
    obtain ⟨n,rfl⟩ := onto i
    exact ⟨n,hi⟩
  have allPieces (n) : ProductConclusion (restrict E (Y n)) :=
    piece_product act orb D B moves h (sub _) (hf _) (idx n).2.1.property _
  have result := glue D fib Y m cov allPieces
  exact ⟨result,(nonDomination_iff D result.bound).mpr⟩

end OccasionalBounds
