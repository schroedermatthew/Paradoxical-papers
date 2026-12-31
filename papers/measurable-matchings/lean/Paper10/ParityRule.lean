import Paper10.OneEnded
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity

/-!
# Paper 10: selecting edges with given parities (proof of Proposition 13)

Let `p` be a one-ended function along the edges. For a Borel set `B` we select the edge `x p(x)` if the number of the descendants of `x` in `B`
is odd. Then the number of selected edges at `x` is odd exactly for the points of `B` (`selected_parity`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {p : X → X} {B : Set X} {x y : X}

/-- The descendants of `x`, including `x` itself. -/
def descendants (p : X → X) (x : X) : Set X := {y | ∃ k, p^[k] y = x}

/-- The edge from `x` to `p x` is selected if the number of the descendants of `x` in `B` is odd. -/
def Picked (p : X → X) (B : Set X) (x : X) : Prop := Odd (descendants p x ∩ B).ncard

/-- The selected edges, in both directions. -/
def Sel (p : X → X) (B : Set X) (x y : X) : Prop := (Picked p B x ∧ p x = y) ∨ (Picked p B y ∧ p y = x)

theorem Sel.symm (h : Sel p B x y) : Sel p B y x := Or.symm h

theorem Sel.adj (hp : ∀ x, G.Adj x (p x)) (h : Sel p B x y) : G.Adj x y := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hp x
  · exact (hp y).symm

/-- The descendants of `x` other than `x` are the descendants of the children of `x`. -/
theorem descendants_eq (x : X) : descendants p x = {x} ∪ ⋃ y ∈ {y | p y = x}, descendants p y := by
  ext z
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact .inl hk
    | succ k =>
      rw [iterate_succ_apply'] at hk
      exact .inr (mem_biUnion (show p^[k] z ∈ {y | p y = x} from hk) ⟨k, rfl⟩)
  · rintro (h | h)
    · exact ⟨0, h⟩
    · obtain ⟨y, hy, k, hk⟩ := mem_iUnion₂.1 h
      exact ⟨k + 1, by rw [iterate_succ_apply', hk]; exact hy⟩

/-- Different children have disjoint sets of descendants. -/
theorem disjoint_descendants (hx : ∀ k, 0 < k → p^[k] x ≠ x) {y y' : X} (hy : p y = x) (hy' : p y' = x) (hne : y ≠ y') :
    Disjoint (descendants p y) (descendants p y') := by
  have key : ∀ {y y' z : X} {k k' : ℕ}, p y = x → p y' = x → p^[k] z = y → p^[k'] z = y' → k < k' → False := by
    intro y y' z k k' hy hy' hk hk' h
    refine hx (k' - k) (by omega) ?_
    have h1 : p^[k' - k] y = y' := by rw [← hk, ← iterate_add_apply, show k' - k + k = k' by omega, hk']
    rw [← hy, ← iterate_succ_apply, iterate_succ_apply', h1, hy', hy]
  refine Set.disjoint_left.2 fun z ⟨k, hk⟩ ⟨k', hk'⟩ => ?_
  rcases lt_trichotomy k k' with h | rfl | h
  · exact key hy hy' hk hk' h
  · exact hne (hk.symm.trans hk')
  · exact key hy' hy hk' hk h

/-- **The parity of the number of selected edges.** Suppose that `x` does not return to itself and that the sets of descendants of `x` and of
its children are finite. Then the number of selected edges at `x` is odd if and only if `x` belongs to `B`. -/
theorem selected_parity (hfin : ∀ x, (G.neighborSet x).Finite) (hp : ∀ x, G.Adj x (p x)) (hx : ∀ k, 0 < k → p^[k] x ≠ x)
    (hD : (descendants p x).Finite) : Odd {y | Sel p B x y}.ncard ↔ x ∈ B := by
  classical
  -- the children of `x`
  have hC : {y | p y = x}.Finite := (hfin x).subset fun y hy => by
    have h1 := (hp y).symm
    rw [show p y = x from hy] at h1; exact h1
  have hDy : ∀ y ∈ {y | p y = x}, (descendants p y).Finite := fun y hy => hD.subset (by
    rw [descendants_eq x]; exact fun z hz => .inr (mem_biUnion hy hz))
  let C := hC.toFinset
  -- the number of descendants of `x` in `B`
  have h1 : (descendants p x ∩ B).ncard = (if x ∈ B then 1 else 0) + ∑ y ∈ C, (descendants p y ∩ B).ncard := by
    have h2 : descendants p x ∩ B = (if x ∈ B then {x} else ∅) ∪ ⋃ y ∈ C, (descendants p y ∩ B) := by
      conv_lhs => rw [descendants_eq x, union_inter_distrib_right]
      congr 1
      · split_ifs with h
        · exact inter_eq_left.2 (singleton_subset_iff.2 h)
        · exact eq_empty_of_forall_notMem fun z hz => h ((show z = x from hz.1) ▸ hz.2)
      · ext z
        simp only [mem_inter_iff, mem_iUnion, exists_prop, C, Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨fun ⟨⟨y, h3, h4⟩, h5⟩ => ⟨y, h3, h4, h5⟩, fun ⟨y, h3, h4, h5⟩ => ⟨⟨y, h3, h4⟩, h5⟩⟩
    have h3 : Disjoint (if x ∈ B then {x} else ∅ : Set X) (⋃ y ∈ C, (descendants p y ∩ B)) := by
      refine Set.disjoint_left.2 fun z hz h => ?_
      have hzx : z = x := by
        split_ifs at hz
        · exact hz
        · exact absurd hz (notMem_empty z)
      obtain ⟨y, hy, ⟨k, hk⟩, -⟩ := mem_iUnion₂.1 h
      refine hx (k + 1) (Nat.succ_pos k) ?_
      rw [← hzx, iterate_succ_apply', hk, hzx]; exact hC.mem_toFinset.1 hy
    have h4 : (⋃ y ∈ C, (descendants p y ∩ B)).Finite := C.finite_toSet.biUnion fun y hy => (hDy y (hC.mem_toFinset.1 hy)).inter_of_left _
    have h5 : (⋃ y ∈ C, (descendants p y ∩ B)).ncard = ∑ y ∈ C, (descendants p y ∩ B).ncard := by
      let F : X → Finset X := fun y => if hy : y ∈ {y | p y = x} then ((hDy y hy).inter_of_left B).toFinset else ∅
      have h6 : ∀ y ∈ C, ((F y : Finset X) : Set X) = descendants p y ∩ B := fun y hy => by
        have hy' := hC.mem_toFinset.1 hy
        simp only [F, dite_eq_left hy', Finite.coe_toFinset]
      have h7 : (⋃ y ∈ C, (descendants p y ∩ B)) = ((C.biUnion F : Finset X) : Set X) := by
        rw [Finset.coe_biUnion]; exact iUnion₂_congr fun y hy => (h6 y hy).symm
      rw [h7, ncard_coe_finset, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun y hy => by rw [← ncard_coe_finset, h6 y hy]
      · intro y hy y' hy' hne
        change Disjoint (F y) (F y')
        rw [← Finset.disjoint_coe, h6 y hy, h6 y' hy']
        exact (disjoint_descendants hx (hC.mem_toFinset.1 hy) (hC.mem_toFinset.1 hy') hne).mono inter_subset_left inter_subset_left
    rw [h2, ncard_union_eq h3 (by split_ifs <;> exact toFinite _) h4, h5]
    split_ifs <;> simp
  -- the selected edges at `x`
  have h2 : {y | Sel p B x y}.ncard = (if Picked p B x then 1 else 0) + (C.filter fun y => Picked p B y).card := by
    have h3 : {y | Sel p B x y} = (if Picked p B x then {p x} else ∅) ∪ ((C.filter fun y => Picked p B y : Finset X) : Set X) := by
      ext y
      simp only [Sel, mem_ofPred_eq, mem_union, Finset.coe_filter, C, Finite.mem_toFinset]
      refine or_congr ?_ and_comm
      split_ifs with h
      · exact ⟨fun h' => h'.2.symm, fun h' => ⟨h, h'.symm⟩⟩
      · exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h' (notMem_empty y)⟩
    have h4 : Disjoint (if Picked p B x then {p x} else ∅ : Set X) ((C.filter fun y => Picked p B y : Finset X) : Set X) := by
      refine Set.disjoint_left.2 fun z hz h => ?_
      have hz' : z = p x := by
        split_ifs at hz
        · exact hz
        · exact absurd hz (notMem_empty z)
      have h5 : p z = x := hC.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 h)).1
      exact hx 2 two_pos (by rw [iterate_succ_apply', iterate_one, ← hz', h5])
    rw [h3, ncard_union_eq h4 (by split_ifs <;> exact toFinite _) (Finset.finite_toSet _), ncard_coe_finset]
    split_ifs <;> simp
  -- the parities
  have h3 : Odd (∑ y ∈ C, (descendants p y ∩ B).ncard) ↔ Odd (C.filter fun y => Picked p B y).card := by
    rw [Finset.odd_sum_iff_odd_card_odd]
    exact Iff.of_eq (congrArg (fun s : Finset X => Odd s.card) (Finset.filter_congr fun y _ => Iff.rfl))
  have h4 : Picked p B x ↔ Odd ((if x ∈ B then 1 else 0) + ∑ y ∈ C, (descendants p y ∩ B).ncard) := by rw [Picked, h1]
  rw [h2]
  rw [Nat.odd_add] at h4
  rw [Nat.odd_add, ← Nat.not_odd_iff_even, ← h3]
  rw [← Nat.not_odd_iff_even] at h4
  by_cases hxB : x ∈ B <;> by_cases hP : Picked p B x <;> simp_all

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X]

/-- The selection is Borel. -/
theorem measurable_sel (hpm : Measurable p) (hpr : ∀ x, R.r x (p x)) (hB : MeasurableSet B) : Measurable fun q : X × X => Sel p B q.1 q.2 := by
  have h1 : Measurable fun q : X × X => q.2 ∈ descendants p q.1 ∩ B :=
    (Measurable.exists fun k => ((hpm.iterate k).comp measurable_snd).eq measurable_fst).and (hB.mem.comp measurable_snd)
  have h2 : Measurable fun x => ((descendants p x ∩ B).encard : ℝ≥0∞) :=
    R.measurable_encard measurable_id h1 fun x y ⟨⟨k, hk⟩, _⟩ => hk ▸ R.equiv.symm (rel_iterate hpr k y)
  have h3 : Measurable fun x => Picked p B x := by
    have h4 : (fun x => Picked p B x) = fun x => ∃ n : ℕ, Odd n ∧ ((descendants p x ∩ B).encard : ℝ≥0∞) = n := by
      funext x
      refine propext ⟨fun h => ?_, fun ⟨n, hn, h⟩ => ?_⟩
      · refine ⟨_, h, ?_⟩
        rw [← (finite_of_ncard_ne_zero h.pos.ne').cast_ncard_eq]; rfl
      · have h5 : (descendants p x ∩ B).encard = n := by
          have : ((descendants p x ∩ B).encard : ℝ≥0∞) = ((n : ℕ∞) : ℝ≥0∞) := by rw [h]; rfl
          exact_mod_cast this
        rw [Picked, ncard_def, h5]; exact hn
    rw [h4]
    exact Measurable.exists fun n => measurable_const.and (h2.eq_const _)
  exact ((h3.comp measurable_fst).and ((hpm.comp measurable_fst).eq measurable_snd)).or
    ((h3.comp measurable_snd).and ((hpm.comp measurable_snd).eq measurable_fst))

/-- **Selections with given parities.** In a four-regular forest there is a null set `Z`, a union of components, such that for every Borel set
`B` a Borel set of edges has, at every vertex outside `Z`, an odd number of edges exactly if the vertex lies in `B`. -/
theorem exists_selection [IsProbabilityMeasure μ] {φ : X → ℝ} (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hac : G.IsAcyclic)
    (hreg : ∀ x, (G.neighborSet x).ncard = 4) :
    ∃ Z, MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, R.r x y → x ∈ Z → y ∈ Z) ∧ ∀ B, MeasurableSet B → ∃ S : X → X → Prop,
      (Measurable fun q : X × X => S q.1 q.2) ∧ (∀ x y, S x y → S y x) ∧ (∀ x y, S x y → G.Adj x y) ∧
      ∀ x ∉ Z, (Odd {y | S x y}.ncard ↔ x ∈ B) := by
  obtain ⟨Z, p, hZ, hZ0, hZs, hpm, hp, h⟩ := exists_one_ended hG hφ hφm hac hreg
  refine ⟨Z, hZ, hZ0, hZs, fun B hB => ⟨Sel p B, measurable_sel hpm (fun x => hG.rel (hp x)) hB, fun _ _ => Sel.symm, fun _ _ => Sel.adj hp, ?_⟩⟩
  exact fun x hx => selected_parity hG.finite hp (h x hx).1 (h x hx).2

end Paper10
