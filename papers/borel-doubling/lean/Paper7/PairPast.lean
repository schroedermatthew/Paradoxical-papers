import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder

/-!
# Paper 7, §8.2. Pairing the children with odd pasts

For each point, a finite move label specifies its parent. The rank increases strictly
toward the parent. A child is indexed by its chosen label, even when several labels act
alike. The local list consists of the children passed upwards and, if needed, the parent.
-/

noncomputable section
open Classical

namespace Paper7.Pairing

variable {I X : Type*}

/-- A step toward the parent. -/
def parent (g : I → X ≃ X) (a : X → I) (x : X) : X := g (a x) x

/-- The past includes the point itself. -/
def past (g : I → X ≃ X) (a : X → I) (x : X) : Set X :=
  {y | ∃ j : ℕ, (parent g a)^[j] y = x}

/-- A walk in the parent direction strictly increases rank at each step. -/
theorem rank_iterate (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (y : X) (j : ℕ) :
    r y + j ≤ r ((parent g a)^[j] y) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hr _))

variable [Fintype I] [LinearOrder I]

/-- Exactly one input slot per child. -/
def inputs (g : I → X ≃ X) (a : X → I) (x : X) : Finset I :=
  Finset.univ.filter (fun i => a ((g i).symm x) = i)

theorem mem_inputs {g : I → X ≃ X} {a : X → I} {x : X} {i : I} :
    i ∈ inputs g a x ↔ a ((g i).symm x) = i := by simp [inputs]

theorem parent_of_input {g : I → X ≃ X} {a : X → I} {x : X} {i : I}
    (h : i ∈ inputs g a x) : parent g a ((g i).symm x) = x := by
  simp [parent, mem_inputs.mp h]

/-- Past as the union of the singleton root and the children's pasts. -/
theorem past_rec (g : I → X ≃ X) (a : X → I) (x : X) :
    past g a x = insert x (⋃ i ∈ inputs g a x, past g a ((g i).symm x)) := by
  ext y
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | zero => exact Or.inl hj
    | succ j =>
      rw [Function.iterate_succ_apply'] at hj
      let z := (parent g a)^[j] y
      have he : (g (a z)).symm x = z := (g (a z)).symm_apply_eq.mpr hj.symm
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨a z, mem_inputs.mpr (by rw [he]), j, he.symm⟩)
  · rintro (rfl | hy)
    · exact ⟨0, rfl⟩
    obtain ⟨i, hi, j, hj⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, parent_of_input hi]⟩

theorem past_finite (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (x : X) : (past g a x).Finite := by
  induction x using WellFounded.induction (measure r).wf with
  | h x ih =>
    rw [past_rec]
    apply Set.Finite.insert
    refine (inputs g a x).finite_toSet.biUnion fun i hi => ih _ ?_
    have h := hr ((g i).symm x)
    rw [parent_of_input hi] at h
    exact h

/-- A point can reach only one child of the same parent. -/
theorem past_disjoint (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (x : X) :
    (↑(inputs g a x) : Set I).PairwiseDisjoint (fun i => past g a ((g i).symm x)) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  rintro y ⟨m, hm⟩ ⟨n, hn⟩
  have hmono : StrictMono (fun t : ℕ => r ((parent g a)^[t] y)) :=
    strictMono_nat_of_lt_succ fun t => by
      rw [Function.iterate_succ_apply']
      apply hr
  have he : m + 1 = n + 1 := hmono.injective (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hm, hn,
      parent_of_input hi, parent_of_input hj])
  have e : m = n := Nat.succ.inj he
  subst n
  exact hij ((mem_inputs.mp hi).symm.trans ((congrArg a (hm.symm.trans hn)).trans (mem_inputs.mp hj)))

/-- §8.2. Exact past-size equation. -/
theorem past_card (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (x : X) :
    (past g a x).ncard = (∑ i ∈ inputs g a x, (past g a ((g i).symm x)).ncard) + 1 := by
  have hx : x ∉ ⋃ i ∈ inputs g a x, past g a ((g i).symm x) := by
    intro h
    obtain ⟨i, hi, j, hj⟩ := Set.mem_iUnion₂.mp h
    have hlt := hr ((g i).symm x)
    rw [parent_of_input hi] at hlt
    have hge := rank_iterate g a r hr x j
    rw [hj] at hge
    omega
  have hfin := fun i => past_finite g a r hr ((g i).symm x)
  rw [past_rec, Set.ncard_insert_of_notMem hx ((inputs g a x).finite_toSet.biUnion fun i _ => hfin i)]
  congr 1
  let t := fun i => (hfin i).toFinset
  have hd : (↑(inputs g a x) : Set I).PairwiseDisjoint t := by
    intro i hi j hj h
    apply Finset.disjoint_left.mpr
    intro z zi zj
    exact Set.disjoint_left.mp (past_disjoint g a r hr x hi hj h)
      ((hfin i).mem_toFinset.mp zi) ((hfin j).mem_toFinset.mp zj)
  have he : (⋃ i ∈ inputs g a x, past g a ((g i).symm x)) =
      ↑((inputs g a x).biUnion t) := by ext; simp [t]
  rw [he, Set.ncard_coe_finset, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card _ (hfin i)).symm

/-- The list of odd children. -/
def oddChildren (g : I → X ≃ X) (a : X → I) (x : X) : Finset I :=
  (inputs g a x).filter fun i => (past g a ((g i).symm x)).ncard % 2 = 1

theorem past_odd (g : I → X ≃ X) (a : X → I) (r : X → ℕ)
    (hr : ∀ x, r x < r (parent g a x)) (x : X) :
    (past g a x).ncard % 2 = 1 ↔ (oddChildren g a x).card % 2 = 0 := by
  let s := fun i => (past g a ((g i).symm x)).ncard
  have hsum : (∑ i ∈ inputs g a x, s i) % 2 = (oddChildren g a x).card % 2 := by
    have e : ∀ i, s i % 2 = if s i % 2 = 1 then 1 else 0 := fun i => by split <;> omega
    rw [Finset.sum_nat_mod]
    unfold oddChildren
    rw [Finset.card_filter]
    exact congrArg (· % 2) (Finset.sum_congr rfl fun i _ => e i)
  rw [past_card g a r hr]
  change ((∑ i ∈ inputs g a x, s i) + 1) % 2 = 1 ↔ _
  omega

end Paper7.Pairing

