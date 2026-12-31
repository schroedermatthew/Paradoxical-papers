import Paper7.RecurrentCycle

/-! # Paper 7 §6.2. Borel directions with eventually periodic orbits

Choose the first basic table whose iterates from the current vertex
never reverse an edge and eventually repeat. The index cannot increase
on a step. Immediate reversal would force equal indices, contradicting
the test for that very table. Since the index eventually stabilizes,
the resulting orbit is eventually periodic.
-/

noncomputable section
open Set Function Classical Paper7.MarksGame.Table
namespace Paper7.Recurrent.Direction
variable {n : ℕ}

def Domain (a : Z n → Slot) (x : Z n) : Prop :=
  (∀ i : ℕ, a ((go a)^[i+1] x) ≠ rev (a ((go a)^[i] x))) ∧
  ∃ i p : ℕ, 0 < p ∧ (go a)^[i+p] x = (go a)^[i] x

theorem FiniteTable.domain {a : Z n → Slot} {x : Z n} (ok : FiniteTable a x) :
    Domain a x := by
  obtain ⟨s,fin,h,closed⟩ := ok
  have mem (i : ℕ) : (go a)^[i] x ∈ s := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [iterate_succ_apply']
      exact (closed _ ih).1
  refine ⟨fun i => ?_,?_⟩
  · rw [iterate_succ_apply']
    exact (closed _ (mem i)).2
  by_contra! no
  have inj : Injective (fun i : ℕ => (go a)^[i] x) := by
    intro i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (no i (j-i) (by omega) (by rw [Nat.add_sub_of_le lt.le];exact h.symm)).elim
    · exact eq
    · exact (no j (i-j) (by omega) (by rw [Nat.add_sub_of_le gt.le];exact h)).elim
  exact (Set.infinite_range_of_injective inj) (fin.subset (range_subset_iff.mpr mem))

theorem Domain.next {a : Z n → Slot} {x : Z n} (h : Domain a x) : Domain a (go a x) := by
  refine ⟨fun i => ?_,?_⟩
  · rw [← iterate_succ_apply,← iterate_succ_apply]
    exact h.1 _
  · obtain ⟨i,p,pos,eq⟩ := h.2
    refine ⟨i,p,pos,?_⟩
    rw [← iterate_succ_apply,← iterate_succ_apply,iterate_succ_apply',eq,iterate_succ_apply']

theorem measurable_go {a : Z n → Slot} (ha : Measurable a) : Measurable (go a) := by
  have m : Measurable (fun p : Slot × Z n => step p.1 • p.2) :=
    measurable_from_prod_countable_right fun i => (continuous_const_smul (step i)).measurable
  exact m.comp (ha.prodMk measurable_id)

theorem measurable_domain {a : Z n → Slot} (ha : Measurable a) :
    MeasurableSet {x | Domain a x} := by
  have m := (measurable_go ha).iterate
  simp only [Domain,ofPred_and,ofPred_forall,ofPred_exists]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun (ha.comp (m (i+1))) ((measurable_of_countable rev).comp
        (ha.comp (m i)))).compl
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun p =>
      (MeasurableSet.const _).inter (measurableSet_eq_fun (m (i+p)) (m i))


theorem off {x : Z n} (hx : x ∉ freePart n) (g : Γ) : g • x ∉ freePart n := by
  intro h
  exact hx (by simpa using (show g⁻¹ • g • x ∈ freePart n from free_invariant _ h))

/-- The measurable direction, with its two guarantees on the nonfree locus. -/
theorem exists_direction (n : ℕ) :
    ∃ a : Z n → Slot, Measurable a ∧ ∀ x ∉ freePart n,
      a (go a x) ≠ rev (a x) ∧ ∃ i p : ℕ, 0 < p ∧ (go a)^[i+p] x = (go a)^[i] x := by
  obtain ⟨t,ht⟩ := exists_surjective_nat (Tests (Z n) Slot)
  let f := fun k => run (t k)
  let D := fun k x => x ∈ freePart n ∨ Domain (f k) x
  have cover (x : Z n) : ∃ k, D k x := by
    by_cases h : x ∈ freePart n
    · exact ⟨0,Or.inl h⟩
    obtain ⟨u,hu⟩ := coded h
    obtain ⟨k,rfl⟩ := ht u
    exact ⟨k,Or.inr hu.domain⟩
  let r := fun x => Nat.find (cover x)
  let a := fun x => f (r x) x
  have m (k) : Measurable (f k) := run_measurable (t k)
  have md (k) : MeasurableSet {x | D k x} :=
    (free_gdelta n).measurableSet.union (measurable_domain (m k))
  have dom {x} (hx : x ∉ freePart n) : Domain (f (r x)) x :=
    (Nat.find_spec (cover x)).resolve_left hx
  have le {x} (hx : x ∉ freePart n) : r (go a x) ≤ r x :=
    Nat.find_min' (cover _) (Or.inr (dom hx).next)
  refine ⟨a,Measurable.find (p := D) m md cover,fun x hx => ⟨?_,?_⟩⟩
  · intro h
    have l := le (show go a x ∉ freePart n from off hx _)
    rw [back h] at l
    have eq : r (go a x) = r x := (le hx).antisymm l
    change f (r (go a x)) (go a x) = rev (a x) at h
    rw [eq] at h
    exact (dom hx).1 0 h
  · let v := fun i : ℕ => (go a)^[i] x
    have bad (i) : v i ∉ freePart n := by
      induction i with
      | zero => exact hx
      | succ i ih =>
        unfold v
        rw [iterate_succ_apply']
        exact off ih _
    have some : ∃ b, ∃ i, r (v i) = b := ⟨_,0,rfl⟩
    obtain ⟨i,hi⟩ := Nat.find_spec some
    have minr (j) : r (v i) ≤ r (v j) := hi.trans_le (Nat.find_min' some ⟨j,rfl⟩)
    have stays (j : ℕ) : r (v (i+j)) = r (v i) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        apply le_antisymm _ (minr _)
        rw [← Nat.add_assoc]
        have move : v (i+j+1) = go a (v (i+j)) := iterate_succ_apply' _ _ _
        rw [move]
        exact (le (bad _)).trans_eq ih
    have same (j : ℕ) : v (i+j) = (go (f (r (v i))))^[j] (v i) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc,show v (i+j+1) = go a (v (i+j)) from iterate_succ_apply' _ _ _,
          iterate_succ_apply',← ih]
        change step (f (r (v (i+j))) _) • _ = _
        rw [stays]
        rfl
    obtain ⟨j,p,hp,e⟩ := (dom (bad i)).2
    refine ⟨i+j,p,hp,?_⟩
    change v (i+j+p) = v (i+j)
    rw [Nat.add_assoc,same,same,e]

end Paper7.Recurrent.Direction