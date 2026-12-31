import Paper7.ExchangePhysical

/-! # Paper 7, §15.3. Normalization at every finite radius, preserving the range -/

noncomputable section
open Set Function Classical Paper7.Threshold
namespace Paper7.TreeGame

/-- The stabilized assignment never increases the total number of
departures, counted with multiplicity, at any specified rooted type. -/
theorem Exchange.ScheduleAt.limit_traffic {n R : ℕ} (A : Exchange.ScheduleAt n R)
    (s : Exchange.Plan n R) (v : X n) :
    Exchange.traffic (A.limit s) v ≤ Exchange.traffic s v := by
  have sub (k : ℕ) : Exchange.traffic (A.stage s k) v ≤ Exchange.traffic s v := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (Exchange.traffic_le
        (Exchange.involutive (A.stage s k) (A.atTime k)) v
        (fun z => (Exchange.effect (A.stage s k) (A.atTime k) z).weak v)).trans ih
  let k := (Exchange.sources R v).sup (A.time s)
  apply le_trans _ (sub k)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z hz
  rw [(A.stable s z k (Finset.le_sup (f := A.time s) hz)).1]

/-- The schedule type used in the binary radius-three specialization. -/
abbrev Exchange.Schedule := Exchange.ScheduleAt 2 3

theorem Exchange.schedule_exists : Nonempty Exchange.Schedule := Exchange.scheduleAt_exists

/-- A fair enumeration of Borel shortening and exchange rounds. The words
stabilize pointwise. The limiting assignment preserves every omitted type,
has no loop, and satisfies the exchange inequality for radius R. -/
theorem exchange_schedule_at {n R : ℕ} {f : X n → X n} (h : Within n R f)
    (s : Fine.Choice n R f) :
    ∃ g, Within n R g ∧ range g = range f ∧ ∃ u : Fine.Choice n R g,
      u.NormalAt ∧ u.Loopless ∧ ∃ A : Exchange.ScheduleAt n R, u.w = A.limit s.w := by
  obtain ⟨A⟩ := Exchange.scheduleAt_exists (n := n) (R := R)
  have e : Exchange.finish s.w = f := funext s.move
  have hi : Injective (Exchange.finish s.w) := e.symm ▸ h.2.1
  let g := Exchange.finish (A.limit s.w)
  have reg := A.limit_regular s.w s.borel
  have rg : range g = range f := (A.limit_range s.w).trans (congrArg range e)
  let u : Fine.Choice n R g := ⟨A.limit s.w,reg,fun _ => rfl⟩
  refine ⟨g,⟨reg.finish_measurable,A.limit_injective _ hi,?_,?_⟩,rg,u,
    (A.terminal s.w).normal u rfl,(A.terminal s.w).loopless u rfl,A,rfl⟩
  · rw [rg]
    exact h.2.2.1
  · exact fun x => ⟨(u.w x).val,(u.w x).property,u.move x⟩

/-- At radius at most two the legs have length at most one. The
normalized routing still has an opposed crossing by §15.1. -/
theorem radius_bound_of_exchange {n R : ℕ} [NeZero n] (hn : 2 ≤ n) {f : X n → X n}
    (h : Within n R f) (s : Fine.Choice n R f) : 3 ≤ R := by
  obtain ⟨g,hg,_,u,hu,_,_⟩ := exchange_schedule_at h s
  obtain ⟨i,x,_,⟨z,a,b,hz,e⟩,y,c,d,hy,k⟩ := u.opposition hn hg
  have low := hu.2 _ _ _ _ _ _ _ hz hy (by rw [Fine.run,e]; exact k.symm)
  have l := (u.w z).property
  have m := (u.w y).property
  rw [hz,List.length_append,List.length_cons] at l
  rw [hy,List.length_append,List.length_cons] at m
  omega

/-- Simultaneously shorten or exchange paths at countably many Borel
stages. The limiting assignment is again a compression of radius at most
three, with exactly the same omitted vertices, and satisfies the strict
exchange inequality at every pair of opposed crossings. -/
theorem exchange_schedule {f : X 2 → X 2} (h : Within 2 3 f) (s : Fine.Choice 2 3 f) :
    ∃ g, Within 2 3 g ∧ range g = range f ∧ ∃ u : Fine.Choice 2 3 g,
      u.Normal ∧ ∃ A : Exchange.Schedule, u.w = A.limit s.w := by
  obtain ⟨g,hg,e,u,hu,_,A,limit⟩ := exchange_schedule_at h s
  exact ⟨g,hg,e,u,hu,A,limit⟩

theorem exchange {f : X 2 → X 2} (h : Within 2 3 f) (s : Fine.Choice 2 3 f) :
    ∃ g, Within 2 3 g ∧ range g = range f ∧ ∃ u : Fine.Choice 2 3 g, u.Normal := by
  obtain ⟨g,hg,e,u,hu,_⟩ := exchange_schedule h s
  exact ⟨g,hg,e,u,hu⟩

end Paper7.TreeGame
