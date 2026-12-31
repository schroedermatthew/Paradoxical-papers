import Paper7.RecurrentGameLegal

/-! # Paper 7 §6.4. Payoffs on arbitrary streams

A failed declaration loses to a half legal through that round. Simultaneous
first failures receive zero. This makes the game total on natural moves and
penalizes illegal play without changing any score on legal outcomes.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent.Game
variable {n k : ℕ} (P : FreeScores n k) (D : Direction.Compass n)
variable {a : Slot} {p q : Prop} {z : Raw}

def reward (a : Slot) (t : ℤ) (x : Z n) : ℤ :=
  if x ∈ freePart n then P.F a t x
  else if D.a x = a then P.M
  else if D.a (moveTo a x) = rev a then -P.M else 0

theorem measurable_reward (a : Slot) (t : ℤ) : Measurable (reward P D a t) := by
  refine Measurable.ite (free_gdelta n).measurableSet (P.borel _ _) ?_
  exact Measurable.ite (measurableSet_eq_fun D.meas measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun (D.meas.comp (continuous_moveTo _).measurable)
      measurable_const) measurable_const measurable_const)

theorem no_back {x : Z n} (hx : x ∉ freePart n) (e : D.a x = a) :
    D.a (moveTo a x) ≠ rev a := by
  subst a
  exact (D.law _ hx).1

theorem reward_reverse (a : Slot) (t : ℤ) (x : Z n) :
    reward P D (rev a) t (moveTo a x) = -reward P D a (t - rise a x) x := by
  by_cases h : x ∈ freePart n
  · have pos : moveTo a x ∈ freePart n := free_invariant _ h
    rw [reward,reward,ite_eq_left h,ite_eq_left pos,P.flip]
  have f : moveTo a x ∉ freePart n := Direction.off h _
  rw [reward,reward,ite_eq_right h,ite_eq_right f,return_move,rev_rev]
  by_cases e : D.a x = a
  · rw [ite_eq_left e,ite_eq_right (no_back D h e),ite_eq_left e]
  · simp only [ite_eq_right e]
    split <;> simp

def Lead (n : ℕ) (a : Slot) (p q : Prop) (z : Raw) : Prop :=
  ∃ r, Good n a p q z r ∧ ¬Good n (rev a) q p (across a z) r

def CompletePlay (n : ℕ) (a : Slot) (p q : Prop) (z : Raw) : Prop :=
  (∀ t, Good n a p q z t) ∧ (∀ t, Good n (rev a) q p (across a z) t)

theorem Lead.not_back (h : Lead n a p q z) : ¬Lead n (rev a) q p (across a z) := by
  rw [Lead,rev_rev,back]
  obtain ⟨s,g,b⟩ := h
  rintro ⟨t,k,d⟩
  rcases le_total s t with u|u
  · exact b (k.earlier u)
  · exact d (g.earlier u)

theorem CompletePlay.backwards (h : CompletePlay n a p q z) :
    CompletePlay n (rev a) q p (across a z) := by
  rw [CompletePlay,rev_rev,back]
  exact ⟨h.2,h.1⟩

def CompletePlay.point (h : CompletePlay n a p q z) : Z n := ⟨z,glued h.1 h.2⟩

theorem CompletePlay.not_lead (h : CompletePlay n a p q z) : ¬Lead n a p q z :=
  fun ⟨_,_,bad⟩ => bad (h.2 _)

def pay (a : Slot) (p q : Prop) (t : ℤ) (z : Raw) : ℤ :=
  if Lead n a p q z then P.M
  else if Lead n (rev a) q p (across a z) then -P.M
  else if h : CompletePlay n a p q z then reward P D a t h.point else 0

theorem pay_complete (t : ℤ) (h : CompletePlay n a p q z) :
    pay P D a p q t z = reward P D a t h.point := by
  rw [pay,ite_eq_right h.not_lead,ite_eq_right h.backwards.not_lead,dite_eq_left h]

theorem pay_lose (t : ℤ) (h : Lead n (rev a) q p (across a z)) :
    pay P D a p q t z = -P.M := by
  rw [pay,ite_eq_right (fun g => g.not_back h),ite_eq_left h]

theorem pay_bounded (a : Slot) (p q : Prop) (t : ℤ) (z : Raw) :
    -P.M ≤ pay P D a p q t z ∧ pay P D a p q t z ≤ P.M := by
  have := P.pos
  unfold pay reward
  split_ifs <;> try omega
  exact (abs_le.mp (P.bound _ _ _).le)

theorem pay_equal (a : Slot) (p q : Prop) (s t : ℤ) (h : ∀ x, P.F a s x = P.F a t x) :
    pay P D a p q s = pay P D a p q t := by
  funext x
  simp only [pay,reward,h]

theorem pay_reverse (a : Slot) (t : ℤ) (z : Raw) :
    pay P D (rev a) False False t (across a z) = -pay P D a False False t z := by
  by_cases h : CompletePlay n a False False z
  · have blank : rise a h.point = 0 := by
      obtain ⟨o,i⟩ := (h.1 _).status le_rfl
      simp only [rise,delta,CompletePlay.point,o,i,ite_false]
    have e : h.backwards.point = moveTo a h.point := Subtype.ext (across_smul a h.point)
    rw [pay_complete _ _ _ h.backwards,pay_complete _ _ _ h,e,reward_reverse,blank,sub_zero]
  have g : ¬CompletePlay n (rev a) False False (across a z) := by
    intro c
    exact h (by simpa only [back,rev_rev] using c.backwards)
  rw [pay,pay,dite_eq_right g,dite_eq_right h,rev_rev,back]
  by_cases e : Lead n a False False z
  · rw [ite_eq_right e.not_back,ite_eq_left e,ite_eq_left e]
  by_cases f : Lead n (rev a) False False (across a z) <;> simp [e,f]

local instance rawMeasurable : MeasurableSpace Raw := borel _
local instance rawBorel : BorelSpace Raw := ⟨rfl⟩

theorem measurable_lead (n : ℕ) (a : Slot) (p q : Prop) :
    MeasurableSet {z | Lead n a p q z} := by
  unfold Lead
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun t =>
    (good_closed n a p q t).measurableSet.inter
      ((good_closed n (rev a) q p t).preimage (across_cont a)).measurableSet.compl

theorem measurable_pay (a : Slot) (p q : Prop) (t : ℤ) :
    Measurable (pay P D a p q t) := by
  let S := {z | CompletePlay n a p q z}
  have h : MeasurableSet S := by
    change MeasurableSet ({z | ∀ t, Good n a p q z t} ∩
      {z | ∀ t, Good n (rev a) q p (across a z) t})
    simp only [ofPred_forall]
    exact (MeasurableSet.iInter fun i => (good_closed n a p q i).measurableSet).inter
      (MeasurableSet.iInter fun i =>
        ((good_closed n (rev a) q p i).preimage (across_cont a)).measurableSet)
  let f : S → Z n := fun z => CompletePlay.point z.property
  have c : Continuous f := Continuous.subtype_mk continuous_subtypeVal _
  refine Measurable.ite (measurable_lead _ _ _ _) measurable_const
    (Measurable.ite ((measurable_lead n (rev a) q p).preimage (across_cont a).measurable)
      measurable_const ?_)
  exact ((measurable_reward P D a t).comp c.measurable).dite
    (measurable_const (a := (0 : ℤ))) h

end Paper7.Recurrent.Game
