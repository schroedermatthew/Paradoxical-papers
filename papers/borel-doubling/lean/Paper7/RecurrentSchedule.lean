import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Paper7.RecurrentPattern
import Paper7.RecurrentZero

/-! # Paper 7 §§5.2–5.3. Scheduling and parameter recursion

Every finite list of observations recurs arbitrarily late in the
schedule. Until a request uses only earlier levels and earlier
generators it is replaced by the empty request. Unattainable requests
also use an arbitrary earlier witness. All choices at level j are
functions of the preceding levels.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

def scheduled (j : ℕ) : Request :=
  (exists_surjective_nat Request).choose (Nat.unpair j).1

theorem scheduled_late (q : Request) (k : ℕ) : ∃ j ≥ k, scheduled j = q := by
  obtain ⟨i,hi⟩ := (exists_surjective_nat Request).choose_spec q
  exact ⟨Nat.pair i k,Nat.right_le_pair _ _,by rw [scheduled,Nat.unpair_pair]; exact hi⟩

def request (j b : ℕ) : Request :=
  if (scheduled j).fitsAt j b then scheduled j else ∅

theorem request_fits (j b : ℕ) : (request j b).fitsAt j b := by
  unfold request
  split
  · assumption
  · simp [Request.fitsAt]

def vertices (F : Patch) := F.image (fun a => FreeGroup.mk a.1)
def depth (F : Patch) := F.sup (fun a => a.1.length)

def olderSum (p : Plan) (j : ℕ) (f : Rule → ℕ) :=
  ∑ i ∈ Finset.range j, f (p i)

def charge (r : Rule) := 2*r.width*r.budget
def cost (n : ℕ) (p : Plan) (j : ℕ) (F : Patch) :=
  n+3 + 2*(vertices F).card + (vertices F).card * olderSum p j charge

def denominator (n j : ℕ) := 4*n*2^j

/-- An arbitrary witness satisfying a feasible request, otherwise an
arbitrary witness of nonemptiness. The final branch will not be used. -/
def chooseTree (n : ℕ) (p : Plan) (j : ℕ) (q : Request) : Raw :=
  if h : ∃ z, Through n p j z ∧ q.holds z then h.choose
  else if h' : ∃ z, Through n p j z then h'.choose else fun _ => blank

theorem chosen {n j : ℕ} {p : Plan} (q : Request) (a : ∃ z, Through n p j z) :
    Through n p j (chooseTree n p j q) := by
  unfold chooseTree
  split
  · rename_i h
    exact h.choose_spec.1
  · exact a.choose_spec

theorem chosen_holds {n j : ℕ} {p : Plan} {q : Request}
    (a : ∃ z, Through n p j z ∧ q.holds z) : q.holds (chooseTree n p j q) := by
  rw [chooseTree,dite_eq_left a]
  exact a.choose_spec.2

def next (n : ℕ) (p : Plan) (j : ℕ) : Rule :=
  let start := (p (j-1)).stop
  let q := request j start
  let F := fill p j q
  let T := cost n p j F
  { start := start
    width := denominator n j * T + 3
    patch := F
    witness := chooseTree n p j q
    length := (depth F + 1) * olderSum p j Rule.length + 1
    height := (depth F + 1) * olderSum p j Rule.height + 2
    budget := 3*T }

theorem next_congr {n j : ℕ} {p q : Plan} (pos : 0 < j) (same : ∀ i < j, p i = q i) :
    next n p j = next n q j := by
  have hs (f) : olderSum p j f = olderSum q j f := by
    exact Finset.sum_congr rfl fun i h => congrArg f (same i (Finset.mem_range.mp h))
  have hf (u) : fill p j u = fill q j u := by
    ext a
    rw [mem_fill,mem_fill]
    refine exists_congr fun w => and_congr_right fun _ => exists_congr fun i =>
      and_congr_right fun hi => ?_
    rw [same i hi]
  have ht : Through n p j = Through n q j := by
    funext z
    apply propext
    unfold Through
    exact forall_congr' fun i => imp_congr_ctx Iff.rfl fun h => by rw [same i h]
  have hc (u) : chooseTree n p j u = chooseTree n q j u := by
    unfold chooseTree
    rw [ht]
  simp only [next, cost, same (j-1) (by omega), hs, hf, hc]

def plan (n : ℕ) : Plan
  | 0 => base n
  | j+1 => next n (fun i => if _h : i < j+1 then plan n i else base n) (j+1)
termination_by j => j

@[simp] theorem plan_zero (n : ℕ) : plan n 0 = base n := plan.eq_1 _

theorem plan_next (n j : ℕ) (pos : 0 < j) : plan n j = next n (plan n) j := by
  obtain _|j := j
  · omega
  rw [plan]
  exact next_congr pos fun i h => dite_eq_left h

variable {n j : ℕ}

theorem starts (n j : ℕ) : (plan n (j+1)).start = (plan n j).stop := by
  rw [plan_next _ _ (by omega)]
  rfl

theorem width (n j : ℕ) (h : 0 < j) : 3 ≤ (plan n j).width := by
  rw [plan_next n j h,next]
  exact Nat.le_add_left _ _

theorem stop_strict (n j : ℕ) : (plan n j).start < (plan n j).stop := by
  cases j with
  | zero => simp [base,Rule.stop]
  | succ j =>
    have := width n (j+1) (by omega)
    unfold Rule.stop
    omega

theorem start_strict (n : ℕ) : StrictMono (fun i => (plan n i).start) :=
  strictMono_nat_of_lt_succ fun i => (starts n i).symm ▸ stop_strict n i

theorem bounded (n : ℕ) {i j : ℕ} (h : i < j) : (plan n i).stop ≤ (plan n j).start := by
  rw [← starts n i]
  exact (start_strict n).monotone h

theorem covered (n j : ℕ) : Covered (plan n) (plan n j).start j := by
  intro a ha
  induction j with
  | zero => simp [base] at ha
  | succ j ih =>
    by_cases h : a.1 < (plan n j).start
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · rw [starts] at ha
      exact ⟨j,by omega,Rule.mem_slots.mpr ⟨le_of_not_gt h,ha⟩⟩

theorem patch_eq (n j : ℕ) (h : 0 < j) :
    (plan n j).patch = fill (plan n) j (request j (plan n j).start) := by
  have e := plan_next n j h
  rw [e]
  rfl

theorem witness_eq (n j : ℕ) (h : 0 < j) :
    (plan n j).witness = chooseTree n (plan n) j (request j (plan n j).start) := by
  rw [plan_next n j h]
  rfl

theorem older (n j : ℕ) : (plan n j).older j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : 0 < j
    · have e := patch_eq n j h
      intro a ha
      rw [e] at ha
      exact fill_older (fun i hi => ⟨bounded n hi,ih i hi⟩)
        (request_fits j (plan n j).start) a ha
    · obtain rfl := Nat.eq_zero_of_not_pos h
      simp [Rule.older,base]

theorem previous (n j : ℕ) : Previous j (plan n j).start (plan n) :=
  fun i hi => ⟨bounded n hi,older n i⟩

theorem complete (n j : ℕ) : Complete (plan n) (plan n j).patch := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : 0 < j
    · rw [patch_eq _ _ h]
      exact fill_complete (covered n j) (request_fits _ _) ih
    · obtain rfl := Nat.eq_zero_of_not_pos h
      constructor <;> simp [base]

end Paper7.Recurrent
