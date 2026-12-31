import Paper7.ExchangeStep

/-!
# Paper 7, §15.3. Stabilization and the limiting injection

The local sum decreases strictly whenever the word at a source changes
or its scheduled improvement fires. Its minimum is attained at a finite
stage depending on that source. For a fixed destination the possible
sources lie in a finite set, so the limit retains the entire range.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame.Fine
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Exchange

variable {n R : ℕ}

structure ScheduleAt (n R : ℕ) where
  atTime : ℕ → Round n R
  fair : ∀ r N, ∃ k ≥ N, atTime k = r

theorem scheduleAt_exists : Nonempty (ScheduleAt n R) := by
  let a : W n R := ⟨[],by simp⟩
  let : Nonempty (Round n R) := ⟨⟨1,a,a,a,a⟩,0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Round n R)
  refine ⟨⟨fun n => e n.unpair.2,fun r N => ?_⟩⟩
  obtain ⟨k,rfl⟩ := he r
  exact ⟨N.pair k,Nat.left_le_pair _ _,by rw [Nat.unpair_pair]⟩

namespace ScheduleAt
variable (A : ScheduleAt n R) (s : Plan n R)

def stage : ℕ → Plan n R
  | 0 => s
  | k+1 => update (stage k) (A.atTime k)

theorem stage_regular (hs : Regular s) (k : ℕ) : Regular (A.stage s k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact ih.update _

theorem stage_injective (hi : Injective (finish s)) (k : ℕ) : Injective (finish (A.stage s k)) := by
  induction k with
  | zero => exact hi
  | succ k ih => exact injective_update ih _

theorem stage_range (k : ℕ) : range (finish (A.stage s k)) = range (finish s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stage,range_update,ih]

theorem stabilizes (z : X n) :
    ∃ N, ∀ k ≥ N, A.stage s k z = A.stage s N z ∧ ¬ fires (A.stage s k) (A.atTime k) z := by
  let v := fun k => potential (A.stage s k) z
  have sub : Antitone v := antitone_nat_of_succ_le fun _ => potential_le _ _ _
  have hit : ∃ q, ∃ k, v k = q := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hit
  have still (k) (hk : N ≤ k) :
      ¬ fires (A.stage s k) (A.atTime k) z ∧ A.stage s (k+1) z = A.stage s k z := by
    have h : ¬ (fires (A.stage s k) (A.atTime k) z ∨
        update (A.stage s k) (A.atTime k) z ≠ A.stage s k z) := by
      intro e
      have hlt : v (k+1) < v k := decrease e
      have hmin : Nat.find hit ≤ v (k+1) := Nat.find_min' hit ⟨_,rfl⟩
      exact (not_lt.mpr hmin) ((hlt.trans_le (sub hk)).trans_eq hN)
    exact ⟨fun e => h (.inl e),not_not.mp (fun e => h (.inr e))⟩
  refine ⟨N,fun k hk => ⟨?_,(still k hk).1⟩⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (still _ hk).2.trans ih

def time (z : X n) : ℕ := (A.stabilizes s z).choose
def limit (z : X n) : W n R := A.stage s (A.time s z) z

theorem stable (z : X n) (k : ℕ) (hk : A.time s z ≤ k) :
    A.stage s k z = A.limit s z ∧ ¬ fires (A.stage s k) (A.atTime k) z :=
  (A.stabilizes s z).choose_spec k hk

theorem limit_regular (hs : Regular s) : Regular (A.limit s) := by
  intro a
  have e : {z | A.limit s z = a} =
      ⋃ N : ℕ, ⋂ m : ℕ, {z | A.stage s (N + m) z = a} := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter]
    constructor
    · exact fun h => ⟨A.time s z,fun m => ((A.stable s z _ (Nat.le_add_right _ m)).1).trans h⟩
    · rintro ⟨N,h⟩
      exact ((A.stable s z _ (Nat.le_add_left _ N)).1).symm.trans (h (A.time s z))
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => A.stage_regular s hs _ _

theorem limit_injective (hi : Injective (finish s)) : Injective (finish (A.limit s)) := by
  intro z y e
  apply A.stage_injective s hi (max (A.time s z) (A.time s y))
  rw [finish,finish,(A.stable s z _ (le_max_left _ _)).1,(A.stable s y _ (le_max_right _ _)).1]
  exact e

theorem limit_range : range (finish (A.limit s)) = range (finish s) := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    rw [← A.stage_range s (A.time s z)]
    exact ⟨z,rfl⟩
  · intro hv
    let k := (sources R v).sup (A.time s)
    rw [← A.stage_range s k] at hv
    obtain ⟨z,hz⟩ := hv
    have mem := within_sources (A.stage s k z).property hz
    have le : A.time s z ≤ k := Finset.le_sup (f := A.time s) mem
    exact ⟨z,by rw [finish,← (A.stable s z k le).1]; exact hz⟩

theorem terminal : Terminal (A.limit s) := by
  intro t z h
  let r : Round n R := (t,(paint t).shade z)
  obtain ⟨k,hk,e⟩ := A.fair r (max (A.time s z) (A.time s (t.g • z)))
  obtain ⟨l,no⟩ := A.stable s z k ((le_max_left _ _).trans hk)
  have u := (A.stable s (t.g • z) k ((le_max_right _ _).trans hk)).1
  apply no
  rw [e]
  exact ⟨rfl,l.trans h.left,u.trans h.right,h.fixed,h.first,h.second,h.drops,h.near,h.far⟩

end ScheduleAt
end Paper7.TreeGame.Exchange
