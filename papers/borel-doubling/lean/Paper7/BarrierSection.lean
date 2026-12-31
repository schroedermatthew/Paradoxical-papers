import Paper7.BarrierForce
import Paper7.BarrierBinary
import Paper7.TreeDivision

/-! # Paper 7 §§12.1 and 12.4. Distance tests for finite self-injections

The first result constructs the game objective directly from a Borel
injection and a complete Borel set. The last reduction isolates the
stationary interior construction still required in §§12.2–12.3.
-/

noncomputable section

open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)
open MeasureTheory

namespace Paper7.TreeGame

variable {n : ℕ} [NeZero n]

/-- The omitted indicator is exactly the divergence of the uncut
one-tag flow. Every color has neutral optimal strategies. -/
theorem terminal_field (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x) :
    ∃ p : EdgeField n, (∀ i, Measurable (p i)) ∧ Neutral p ∧
      (∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B) ∧
      ∀ x, div p x = if x ∈ range f then 0 else 1 := by
  obtain ⟨w,hfin,meas,_,eq⟩ := Lists.first_move
    (fun g => (continuous_const_smul g).measurable) hf (S := S) move
  let l : Code (Γ n) (X n) 1 1 := fun p => (w p.1,0)
  have lf : (range l).Finite := (hfin.prod (finite_univ (α := Fin 1))).subset (by
    rintro _ ⟨p,rfl⟩
    exact ⟨mem_range_self _,trivial⟩)
  have lm (t) : MeasurableSet {p | l p = t} := by
    have h : {p | l p = t} = Prod.fst ⁻¹' {x | w x = t.1} := by
      ext p
      exact ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (Subsingleton.elim _ _)⟩
    rw [h]
    exact (meas _).preimage measurable_fst
  have li : Injective (dispatch l) := by
    intro x y e
    have he : w x.1 • x.1 = w y.1 • y.1 := congrArg Prod.fst e
    rw [eq,eq] at he
    exact Prod.ext (hi he) (Subsingleton.elim _ _)
  let := lf.fintype
  let P := Label.routes l lm
  have ha : ∀ x, P.arrivals x ≤ (1:ℕ) := Label.arrivals l lm li
  have hd (x) : P.arrivals x - P.departures x ≤ (0:ℕ) := by
    have hh : P.departures x = (1:ℕ) := Label.departures l lm x
    have := ha x
    omega
  have h : Neutral (P.net P.R) := (P.cutGames (by omega) ha hd).neutral (by omega)
  refine ⟨P.net P.R,P.measurable_net _,h,⟨P.R,by omega,fun _ _ => P.bounded _ _ _⟩,fun x => ?_⟩
  have one := ha x
  rw [P.div_net]
  unfold P at one ⊢
  rw [Label.departures,Label.arrival_count]
  rw [Label.arrival_count] at one
  split
  · rename_i mem
    obtain ⟨y,rfl⟩ := mem
    let t : range l := ⟨l (y,0),mem_range_self _⟩
    have he : (0,t) ∈ Label.incoming l (f y) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change l ((w y)⁻¹ • f y,0) = l (y,0)
      rw [← eq, inv_smul_smul]
    have := Finset.card_pos.mpr ⟨_,he⟩
    omega
  · rename_i miss
    suffices (Label.incoming l x).card = 0 by omega
    by_contra! ne
    obtain ⟨a,hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    have e : l (a.2.val.1⁻¹ • x,a.1) = a.2.val := (Finset.mem_filter.mp hmem).2
    refine miss ⟨a.2.val.1⁻¹ • x,?_⟩
    rw [← eq, show w (a.2.val.1⁻¹ • x) = a.2.val.1 from congrArg Prod.fst e,smul_inv_smul]

omit [NeZero n] in
theorem complete_of_hits {A : Set (X n)} (hit : ∀ x, ∃ g : Γ n, g • x ∈ A) :
    Barrier.Complete turn A := by
  intro x
  obtain ⟨g,hg⟩ := hit x
  obtain ⟨w,rfl⟩ := as_word g
  rw [smul_word] at hg
  exact ⟨w,hg⟩

/-- The full distance assertion of §12.1, for any complete Borel section. -/
theorem section_game_bound (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x)
    {A : Set (X n)} (hA : MeasurableSet A) (h : Barrier.Complete turn A) :
    ∃ (p : EdgeField n) (K : ℕ), (∀ i, Measurable (p i)) ∧
      (∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B) ∧
      (∀ x, div p x = if x ∈ range f then 0 else 1) ∧
      ∀ r c, Inside r (Goal (score p) (nearDist h.dist) r c K) := by
  obtain ⟨p,hp,hntr,hb,hd⟩ := terminal_field hn f hf hi S move
  have pos (x) : 0 ≤ div p x := by rw [hd]; split <;> omega
  obtain ⟨K,hK⟩ := distance_bound hn p hp hntr pos ⟨hb.choose,fun _ _ => (hb.choose_spec.2 _ _).2⟩ h.dist
    (h.measurable hA (fun c => (continuous_turn c).measurable)) h.distance
  exact ⟨p,K,hp,hb,hd,hK⟩

end Paper7.TreeGame
