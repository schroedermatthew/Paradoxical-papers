import Paper7.Boundary
import Paper7.TreePacking
import Paper7.BarrierResidue

/-! # Paper 7, §§8.3 and 11. The terminal score of a tagged family -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame
variable {n : ℕ}

namespace Routes
variable {A : Type} [Fintype A] (P : Routes n A)

theorem div_net (x : X n) : div (P.net P.R) x = P.departures x - P.arrivals x := by
  have h := P.full (t := (P.R:ℤ)+1) (by omega) x
  unfold balance at h
  simp only [add_sub_cancel_right, P.high (t := (P.R:ℤ)+1) (by omega)] at h
  unfold div
  omega

variable [NeZero n]
theorem test (t b : ℤ) (h : ∀ x, balance P.net t x ≤ b) :
    Test (P.game t) (P.game (t-1)) b := by
  intro I O hi ho hd
  obtain ⟨v,hv⟩ := P.simultaneous t I O hi ho hd
  refine ⟨v,fun u => ?_⟩
  obtain ⟨x,hx⟩ := hv u
  exact hx.trans_le (h x)

def cutGames {j m : ℕ} (hj : j < n) (count : ∀ x, P.arrivals x ≤ j)
    (fullBound : ∀ x, P.arrivals x - P.departures x ≤ (m:ℤ)) : CutGames n P.R m where
  p := P.game
  meas := P.measurable_game
  bound := fun t c => ⟨P.R,fun _ _ => P.bounded _ _ _⟩
  low := fun t ht c _ _ => P.low ht c _
  high := fun c => funext fun _ => funext fun _ => P.high (by omega) c _
  stars t := ⟨j,by exact_mod_cast hj,P.test _ _ fun x =>
    (P.inward t x).trans (max_le (count x) (by omega))⟩
  terminal := by
    have hh := P.test ((P.R:ℤ)+1) (m:ℤ) fun x => by
      rw [P.full (by omega)]
      exact fullBound x
    simpa only [add_sub_cancel_right] using hh

end Routes

/-- §11.3 on the rooted space. A prescribed finite neighborhood always
contains a destination, even if some types admit several moves to it. -/
theorem dense_covered (r : ℕ) (hn : 2 ≤ n) (w : X n → Γ n) (hf : (range w).Finite)
    (hm : ∀ g, MeasurableSet {x | w x = g}) (hi : Injective (fun x => w x • x)) :
    Dense {x | ∀ u : List (Palette n), u.length ≤ r →
      (u.map generator).prod • x ∈ range (fun y => w y • y)} := by
  let : NeZero n := ⟨by omega⟩
  let l : Code (Γ n) (X n) 1 1 := fun p => (w p.1,0)
  have lf : (range l).Finite := (hf.prod (finite_univ (α := Fin 1))).subset (by
    rintro _ ⟨p,rfl⟩
    exact ⟨mem_range_self _,trivial⟩)
  have lm (t) : MeasurableSet {p | l p = t} := by
    have h : {p | l p = t} = Prod.fst ⁻¹' {x | w x = t.1} := by
      ext p
      exact ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (Subsingleton.elim _ _)⟩
    rw [h]
    exact (hm _).preimage measurable_fst
  have li : Injective (dispatch l) := fun _ _ e =>
    Prod.ext (hi (congrArg Prod.fst e)) (Subsingleton.elim _ _)
  let := lf.fintype
  let P := Label.routes l lm
  have ha : ∀ x, P.arrivals x ≤ (1:ℕ) := Label.arrivals l lm li
  have he : ∀ x, P.departures x = (1:ℕ) := Label.departures l lm
  have hd (x) : P.arrivals x - P.departures x ≤ (0:ℕ) := by
    have := ha x
    rw [he]
    omega
  let B := P.cutGames (by omega) ha hd
  have h : Neutral (P.net P.R) := B.neutral (by omega)
  apply (dense_ball h (fun x => by rw [P.div_net]; have := hd x; omega) r).mono
  intro z hz u hu
  let x := (u.map generator).prod • z
  have hx : div (P.net P.R) x = 0 := Ball.walk hz u hu
  rw [P.div_net,he] at hx
  change _ - (Label.routes l lm).arrivals x = 0 at hx
  rw [Label.arrival_count] at hx
  obtain ⟨a,hmem⟩ := Finset.card_pos.mp (show 0 < (Label.incoming l x).card by omega)
  have e : l (a.2.val.1⁻¹ • x,a.1) = a.2.val := (Finset.mem_filter.mp hmem).2
  refine ⟨a.2.val.1⁻¹ • x,?_⟩
  change w (a.2.val.1⁻¹ • x) • (a.2.val.1⁻¹ • x) = x
  rw [show w (a.2.val.1⁻¹ • x) = a.2.val.1 from congrArg Prod.fst e,smul_inv_smul]

theorem dense_image (hn : 2 ≤ n) (w : X n → Γ n) (hf : (range w).Finite)
    (hm : ∀ g, MeasurableSet {x | w x = g}) (hi : Injective (fun x => w x • x)) :
    Dense (range (fun x => w x • x)) := by
  apply (dense_covered 0 hn w hf hm hi).mono
  intro x h
  simpa using h [] le_rfl

end Paper7.TreeGame
