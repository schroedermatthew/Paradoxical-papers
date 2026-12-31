import Paper11.Params
import Paper3.ChargesPosT

/-!
# Paper 11, Lemma 9 (Section 6.3): the unmarked weights

An ordered list has `d` slots with different colors and with vectors. The weights `ω i j L` are those of Paper 3 (Section 6.1 there): start with equal
weights on the full lists, and move a small amount for each deficient admissible list. Parts 1 to 3 are proved in Paper 3. Part 4 is new: at the terminal
level the moves are between lists with the same colors and the same last blocks in the slots that are kept.
-/

namespace Paper11

open Finset Paper3 PartialForests BlockTreeSpec Charges TableAlgebra

namespace Par

variable (p : Par) (i : Bool)

/-- The ordered lists. The last entry labels copies by permutations of the slots. It is invisible in the unmarked tree, but its multiplicity enters the two counts in the transfer size of Section 6.3. -/
abbrev OList := OrdList p.d p.a0 p.a1 p.g Unit

/-- The mass `N_j` of level `j`. -/
abbrev mass (j : Fin (2 * p.m + 1)) : ℚ := levelMass p.d p.m j

/-- The terminal level. -/
abbrev top : Fin (2 * p.m + 1) := ⟨2 * p.m, Nat.lt_succ_self _⟩

/-- The unmarked weights. -/
noncomputable abbrev ω (j : Fin (2 * p.m + 1)) (L : p.OList) : ℚ := fullPlusDeficitWeight p.three_le i j L

variable {p}

/-- What the kept slots of a terminal show: the colors and the last blocks of the vectors. -/
def seen (L : p.OList) : {r // r ≠ rLast p.three_le} → Fin (p.d + 1) × GBox p.g := fun r => (L.1.1 r, gBlock (L.2.1 r))

open Classical in
/-- The number `J` of ordered full lists. -/
noncomputable def numFull (p : Par) : ℕ := (univ.filter fun L : p.OList => isFullList L).card

theorem numFull_pos : 0 < p.numFull := card_pos.2 (fullLists_nonempty p.three_le)

theorem mass_top : p.mass p.top = p.d := by
  have h1 := p.one_le
  rw [mass, levelMass, ite_eq_right (by change 2 * p.m ≠ 0; omega)]
  simp

/-- The two lists of a move at a level above the starting level look the same in the kept slots. -/
theorem seen_transfer {j : Fin (2 * p.m + 1)} {L : p.OList} (h : isDeficientPair i j L) (k : ℕ) :
    seen (transferStepPair p.three_le L k).1 = seen (transferStepPair p.three_le L k).2 := by
  classical
  -- the last block of the vector in the last slot is not changed by filling the deficit
  have h1 : gBlock ((fixDeficitList p.three_le L).2.1 (rLast p.three_le)) = gBlock (L.2.1 (rLast p.three_le)) := by
    funext t
    refine Fin.ext ?_
    have h2 := h.2.1.1 t
    rw [← add_sum_erase _ _ (mem_univ (rLast p.three_le))] at h2
    dsimp only at h2
    have h3 : (gBlock ((fixDeficitList p.three_le L).2.1 (rLast p.three_le)) t).1 =
        p.g t - ∑ r ∈ univ.erase (rLast p.three_le), visBoxVal (L.2.1 r) (Sum.inr (Sum.inr t)) := by
      rw [gBlock, fixDeficitList]
      dsimp only
      rw [Function.update_self]; rfl
    have h4 : (gBlock (L.2.1 (rLast p.three_le)) t).1 = visBoxVal (L.2.1 (rLast p.three_le)) (Sum.inr (Sum.inr t)) := rfl
    omega
  have h2 : ∀ {v v' : ThreeBox p.a0 p.a1 p.g}, gBlock v = gBlock v' → ∀ r : Fin p.d, gBlock (pairLastVec p.three_le v r) = gBlock (pairLastVec p.three_le v' r) :=
    fun {v v'} hv r => by
      rw [pairLastVec, pairLastVec]
      split_ifs
      · exact hv
      · funext t
        refine Fin.ext ?_
        change p.g t - (v (Sum.inr (Sum.inr t))).1 = p.g t - (v' (Sum.inr (Sum.inr t))).1
        rw [show v (Sum.inr (Sum.inr t)) = v' (Sum.inr (Sum.inr t)) from congrFun hv t]
      · rfl
  have h3 : ∀ {v v' : ThreeBox p.a0 p.a1 p.g}, gBlock v = gBlock v' → gBlock (visBoxSub v) = gBlock (visBoxSub v') := fun {v v'} hv => by
    funext t
    refine Fin.ext ?_
    change p.g t - (v (Sum.inr (Sum.inr t))).1 = p.g t - (v' (Sum.inr (Sum.inr t))).1
    rw [show v (Sum.inr (Sum.inr t)) = v' (Sum.inr (Sum.inr t)) from congrFun hv t]
  funext r
  rw [transferStepPair]
  dsimp only
  split_ifs
  · exact Prod.ext rfl (h2 h1 r)
  · exact Prod.ext rfl (h2 (h3 h1) r)

open Classical in
/-- **Lemma 9.** The unmarked weights. The first two statements are part 1, the third is part 2, the fourth is part 3 and the last is part 4. The weights are
rational numbers by definition, and a property that only depends on what the kept slots show is given by a predicate `R` that respects `seen`. -/
theorem lemma9 :
    (∀ j : Fin (2 * p.m + 1), j.1 < 2 * p.m → ∀ L : p.OList, 0 ≤ p.ω i j L ∧
      (0 < p.ω i j L ↔ VisAdmissible p.a0 p.a1 p.g (levelSide i j) fun r => visBoxVal (L.2.1 r))) ∧
    (∀ L : p.OList, 0 ≤ p.ω i p.top L ∧ (0 < p.ω i p.top L ↔ isFullList L)) ∧
    (∀ j, ∑ L : p.OList, p.ω i j L = p.mass j) ∧
    (∀ (j : Fin (2 * p.m + 1)) (hj : j.1 < 2 * p.m) (c : Fin (p.d + 1)) (v : ThreeBox p.a0 p.a1 p.g),
      fwdSlotMass p.three_le (fun v (_ : Unit) _ => v) (p.ω i) j c v =
        bwdSlotMass p.three_le (fun v (_ : Unit) _ => v) (p.ω i) ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ c v) ∧
    ∀ R : p.OList → Prop, (∀ L L', seen L = seen L' → (R L ↔ R L')) →
      ∑ L : p.OList, (if R L then p.ω i p.top L else 0) = p.d / p.numFull * (univ.filter fun L : p.OList => isFullList L ∧ R L).card := by
  have hother : ∀ {j} {L : p.OList}, 0 < p.ω i j L → isFullList L ∨ isDeficientPair i j L := fun {j L} h => by
    by_contra hno
    rw [not_or] at hno
    exact absurd (fullPlusDeficitWeight_eq_zero_of_other p.three_le i hno.1 hno.2) h.ne'
  refine ⟨fun j hj L => ⟨fullPlusDeficitWeight_nonneg _ i j L, fun h => ?_, fun h => ?_⟩, fun L => ⟨fullPlusDeficitWeight_nonneg _ i _ L, fun h => ?_, fun h => ?_⟩,
    fun j => fullPlusDeficitWeight_total _ i j, fun j hj c v => fullPlusDeficitWeight_balanced _ _ i j hj c v, fun R hR => ?_⟩
  · rcases hother h with h1 | h1
    · exact visAdmissible_of_full h1 _
    · exact h1.2.1
  · by_cases h1 : isFullList L
    · exact fullPlusDeficitWeight_pos_of_full _ i j h1
    · exact fullPlusDeficitWeight_pos_of_deficient _ i ⟨hj, h, h1⟩
  · rcases hother h with h1 | h1
    · exact h1
    · exact absurd h1.1 (lt_irrefl _)
  · exact fullPlusDeficitWeight_pos_of_full _ i _ h
  · -- part 4: the moves at the terminal level do not change the total
    have hmove : ∀ (ε : ℚ) (q : Fin (2 * p.m + 1) × p.OList), isDeficientPair i q.1 q.2 →
        ∑ L : p.OList, (if R L then transferDelta p.three_le ε q.1 q.2 p.top L else 0) = 0 := fun ε q hq => by
      have h1 : ∀ L : p.OList, (if R L then transferDelta p.three_le ε q.1 q.2 p.top L else 0) =
          (if L = (transferStepPair p.three_le q.2 (2 * p.m - q.1.1)).2 then (if R L then ε else 0) else 0) -
          (if L = (transferStepPair p.three_le q.2 (2 * p.m - q.1.1)).1 then (if R L then ε else 0) else 0) := fun L => by
        have h2 : transferDelta p.three_le ε q.1 q.2 p.top L =
            (if L = (transferStepPair p.three_le q.2 (2 * p.m - q.1.1)).2 then ε else 0) -
            (if L = (transferStepPair p.three_le q.2 (2 * p.m - q.1.1)).1 then ε else 0) := by
          have h3 := hq.1
          rw [transferDelta, ite_eq_right (by change ¬ 2 * p.m < q.1.1; omega), ite_eq_right (by change ¬ 2 * p.m = q.1.1; omega)]
          convert rfl
        rw [h2]
        by_cases hL : R L <;> simp [hL]
      rw [sum_congr rfl fun L _ => h1 L, sum_sub_distrib]
      have h3 : ∀ a : p.OList, ∑ L, (if L = a then (if R L then ε else 0) else 0) = if R a then ε else 0 := fun a => by
        exact (Fintype.sum_eq_single (f := fun L => if L = a then (if R L then ε else 0) else 0) a fun L hL => ite_eq_right hL).trans (ite_eq_left rfl)
      rw [h3, h3]
      have h4 := hR _ _ (seen_transfer i hq (2 * p.m - q.1.1))
      by_cases h5 : R (transferStepPair p.three_le q.2 (2 * p.m - q.1.1)).1
      · rw [ite_eq_left h5, ite_eq_left (h4.1 h5), sub_self]
      · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 (h4.2 h6), sub_self]
    have hunif : ∀ L : p.OList, unifFullWeight p.top L = if isFullList L then (p.d : ℚ) / p.numFull else 0 := fun L => by
      rw [unifFullWeight]
      dsimp only
      rw [show levelMass p.d p.m p.top = p.d from mass_top]; rfl
    have h1 : ∀ L : p.OList, (if R L then p.ω i p.top L else 0) = (if R L then unifFullWeight p.top L else 0) +
        ∑ q ∈ univ.filter fun q : Fin (2 * p.m + 1) × p.OList => isDeficientPair i q.1 q.2, (if R L then transferDelta p.three_le
          (1 / ((((univ.filter fun q : Fin (2 * p.m + 1) × p.OList => isDeficientPair i q.1 q.2).card : ℚ) + 1) *
            ((univ.filter fun L : p.OList => isFullList L).card : ℚ))) q.1 q.2 p.top L else 0) := fun L => by
      by_cases hL : R L
      · simp only [hL, ite_true]
        rfl
      · simp only [hL, ite_false, sum_const_zero, add_zero]
    rw [sum_congr rfl fun L _ => h1 L, sum_add_distrib, sum_comm, sum_eq_zero (s := univ.filter _) fun q hq => hmove _ q (mem_filter.1 hq).2, add_zero]
    have h2 : ∀ L : p.OList, (if R L then unifFullWeight p.top L else 0) = if isFullList L ∧ R L then (p.d : ℚ) / p.numFull else 0 := fun L => by
      rw [hunif]
      by_cases hL : R L <;> by_cases hL' : isFullList L <;> simp [hL, hL']
    rw [sum_congr rfl fun L _ => h2 L, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end Par

end Paper11
