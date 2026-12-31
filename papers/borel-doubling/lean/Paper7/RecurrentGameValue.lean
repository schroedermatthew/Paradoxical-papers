import Paper7.RecurrentGamePay
import Paper7.RecurrentExteriorBoard

/-! # Paper 7 §§6.4–6.5. Determined values and opposite blank games -/

noncomputable section
open Set Function Classical Paper2.EdgeGame
namespace Paper7.Recurrent.Game
variable {n k : ℕ} (P : FreeScores n k) (D : Direction.Compass n)

def score (a : Slot) (p : Prop) (t : ℤ) : Score Unit ℕ :=
  fun _ u v => pay P D a p False t (join n a u v)

theorem optimum (a : Slot) (p : Prop) (t : ℤ) :
    ∃ b : ℤ, Lower (score P D a p t) () b ∧ Upper (score P D a p t) () b := by
  let : MeasurableSpace Raw := borel _
  let : BorelSpace Raw := ⟨rfl⟩
  exact Games.integerValue (score P D a p t) (fun _ =>
    (measurable_pay P D a p False t).comp (join_cont n a).measurable)
    () ⟨P.M,fun u v => pay_bounded P D a p False t _⟩

def val (a : Slot) (p : Prop) (t : ℤ) := (optimum P D a p t).choose

theorem lower (a : Slot) (p : Prop) (t : ℤ) :
    Lower (score P D a p t) () (val P D a p t) := (optimum P D a p t).choose_spec.1

theorem upper (a : Slot) (p : Prop) (t : ℤ) :
    Upper (score P D a p t) () (val P D a p t) := (optimum P D a p t).choose_spec.2

/-- A fixed guarded half suffices for the defensive lower bound.
The opponent loses if its declarations fail any test. -/
theorem defensive_lower (hn : 2 ≤ n) (a : Slot) (p : Prop) (t : ℤ) :
    -P.M < val P D a p t ∧ ((∀ x, P.F a t x = 0) → 0 ≤ val P D a p t) := by
  obtain ⟨x,hx⟩ := guard_exists hn a p False (fun _ => id)
  obtain ⟨u,hu⟩ := join_copy n a x
  obtain ⟨τ,hτ⟩ := upper P D a p t
  let v := againstFirst τ u
  let z := join n a u v
  have le : pay P D a p False t z ≤ val P D a p t := hτ u
  obtain ⟨guard,g⟩ := hx z (hu v)
  have pos := P.pos
  by_cases r : ∀ i, Good n (rev a) False p (across a z) i
  · have h : CompletePlay n a p False z := ⟨g,r⟩
    rw [pay_complete _ _ _ h,reward] at le
    by_cases hf : h.point ∈ freePart n
    · rw [ite_eq_left hf] at le
      exact ⟨(abs_lt.mp (P.bound a t h.point)).1.trans_le le,
        fun e => (e h.point).ge.trans le⟩
    · have ne : D.a (moveTo a h.point) ≠ rev a := D.no_entry hf guard
      rw [ite_eq_right hf,ite_eq_right ne] at le
      split at le <;> exact ⟨by omega,fun _ => by omega⟩
  · obtain ⟨i,hi⟩ := not_forall.mp r
    have e : Lead n a p False z := ⟨i,g i,hi⟩
    rw [pay,ite_eq_left e] at le
    exact ⟨by omega,fun _ => by omega⟩

theorem defensive_upper (hn : 2 ≤ n) (a : Slot) (p : Prop) (t : ℤ) :
    val P D a p t < P.M ∧ ((∀ x, P.F a t x = 0) → val P D a p t ≤ 0) := by
  obtain ⟨x,hx⟩ := guard_exists hn (rev a) False p (fun h => h.elim)
  obtain ⟨v,hv⟩ := join_copy n (rev a) x
  obtain ⟨σ,hσ⟩ := lower P D a p t
  let u := againstSecond σ v
  let z := join n a u v
  have le : val P D a p t ≤ pay P D a p False t z := hσ v
  have e : join n (rev a) v u = across a z := join_rev n a u v
  obtain ⟨guard,g⟩ := hx (across a z) (e ▸ hv u)
  have pos := P.pos
  by_cases l : ∀ i, Good n a p False z i
  · have h : CompletePlay n a p False z := ⟨l,g⟩
    rw [pay_complete _ _ _ h,reward] at le
    by_cases hf : h.point ∈ freePart n
    · rw [ite_eq_left hf] at le
      exact ⟨le.trans_lt (abs_lt.mp (P.bound a t h.point)).2,
        fun e => le.trans (e h.point).le⟩
    · have hf' : moveTo a h.point ∉ freePart n := Direction.off hf _
      have g' : Guard n (rev a) (moveTo a h.point).val := by
        rw [← across_smul]
        exact guard
      have ne : D.a (moveTo (rev a) (moveTo a h.point)) ≠ rev (rev a) :=
        D.no_entry hf' g'
      rw [return_move,rev_rev] at ne
      rw [ite_eq_right hf,ite_eq_right ne] at le
      split at le <;> exact ⟨by omega,fun _ => by omega⟩
  · obtain ⟨i,hi⟩ := not_forall.mp l
    have bad : Lead n (rev a) False p (across a z) := by
      rw [Lead,rev_rev,back]
      exact ⟨i,g i,hi⟩
    rw [pay_lose _ _ _ bad] at le
    exact ⟨by omega,fun _ => by omega⟩

theorem value_zero (hn : 2 ≤ n) (a : Slot) (p : Prop) (t : ℤ)
    (e : ∀ x, P.F a t x = 0) : val P D a p t = 0 :=
  le_antisymm ((defensive_upper P D hn a p t).2 e) ((defensive_lower P D hn a p t).2 e)

theorem value_high (a : Slot) (p : Prop) (t : ℤ) (h : (P.R : ℤ) ≤ t) :
    val P D a p t = val P D a p P.R := by
  refine Games.sameValue ?_ (optimum P D a p t).choose_spec
    (optimum P D a p P.R).choose_spec
  funext u v
  exact congrFun (pay_equal P D a p False t P.R (fun x => P.high a t x h)) _

theorem anti (a : Slot) (t : ℤ) :
    val P D a False t + val P D (rev a) False t ≤ 0 := by
  obtain ⟨σ,hσ⟩ := lower P D a False t
  obtain ⟨τ,hτ⟩ := lower P D (rev a) False t
  let τ' : Second ℕ := fun r v => τ r (fun j => v j.castSucc)
  obtain ⟨u,v,hu,hv⟩ := compatibility σ τ'
  have e := hσ v
  have f := hτ u
  change v = againstSecond τ u at hv
  rw [← hu,score] at e
  rw [← hv,score,join_rev] at f
  rw [show translate (join n a u v) (edge a) = across a (join n a u v) from rfl,
    pay_reverse] at f
  omega

end Paper7.Recurrent.Game
