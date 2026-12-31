import Paper7.ExchangeStep

/-! # Paper 7, §15.3. The two Borel costs

The first sum counts each starting type only once. Inserting an inverse
translate adds a term precisely when none of the earlier translates
gives the same point. The second sum keeps all multiplicities.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Exchange
variable {n R : ℕ} {s : Plan n R}

/-- An assigned word departing from a specified translate of the summation point. -/
theorem Regular.measurable_departures (hs : Regular s) (q : Γ n) :
    Measurable (fun x => cost x (s (q • x)).val (q • x)) := by
  apply Ordering.measurable_switch (a := fun x => s (q • x))
    (fun w => (hs w).preimage (measurable_action q))
    (fun w x => cost x w.val (q • x))
  intro w
  simpa using measurable_cost (1 : Γ n) q w.val

/-- The Borel function T, with duplicates removed from the finite set of starts. -/
theorem Regular.measurable_traffic (hs : Regular s) : Measurable (traffic s) := by
  let src := fun (x : X n) (q : Γ n) => q⁻¹ • x
  let term := fun x z => cost x (s z).val z
  suffices h : ∀ A : Finset (Γ n),
      Measurable (fun x => ∑ z ∈ A.image (src x), term x z) from h (products n R)
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A _ ih =>
    have seen : MeasurableSet {x | src x q ∈ A.image (src x)} := by
      have eq : {x | src x q ∈ A.image (src x)} =
          ⋃ a : A, {x | src x a.val = src x q} := by
        ext x
        simp [Finset.mem_image]
      rw [eq]
      exact MeasurableSet.iUnion fun a =>
        measurableSet_eq_fun (measurable_action a.val⁻¹) (measurable_action q⁻¹)
    have eq : (fun x => ∑ z ∈ (insert q A).image (src x), term x z) =
        fun x => (if src x q ∈ A.image (src x) then 0 else term x (src x q)) +
          ∑ z ∈ A.image (src x), term x z := by
      funext x
      rw [Finset.image_insert]
      split
      · rename_i h
        rw [Finset.insert_eq_of_mem h,zero_add]
      · exact Finset.sum_insert (by assumption)
    rw [eq]
    exact (measurable_const.ite seen (hs.measurable_departures q⁻¹)).add ih

/-- The Borel function U, indexed by group elements even if two agree at a point. -/
theorem Regular.measurable_potential (hs : Regular s) : Measurable (potential s) := by
  unfold potential
  exact Finset.measurable_sum _ fun q _ => hs.measurable_traffic.comp (measurable_action q)

/-- Both sources of a scheduled pair, including a fixed source, lose cost. -/
theorem both_decrease {r : Round n R} {z : X n} (h : fires s r z) :
    potential (update s r) z < potential s z ∧
      potential (update s r) (r.1.g • z) < potential s (r.1.g • z) := by
  refine ⟨decrease (.inl h),potential_lt (involutive s r) _
    (fun v y => (effect s r y).weak v) ?_⟩
  obtain ⟨_,b,c,d⟩ := h.endpoints
  obtain ⟨q,hq,lt⟩ := h.2.far
  refine ⟨q,hq,?_⟩
  rw [pair,pair,b,c,d,h.2.left,h.2.right,add_comm (cost _ r.1.d.val _),
    add_comm (cost _ r.1.b.val _)]
  exact lt

end Paper7.TreeGame.Exchange
