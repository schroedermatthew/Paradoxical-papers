import Mathlib.Tactic.IntervalCases
import Paper7.RecurrentDevelop

/-! # Paper 7 §5.1. A witness at level zero

Two outgoing directions send each auxiliary state (k,b) to states
(2k,!b) and (2k+1,!b). Each state therefore receives one arrow. Another
n−1 generators carry arrows in the positive direction everywhere.
The unused slots are blank. The resulting tree is used only to show
nonemptiness. Its bits and symmetries impose no constraints on the shift.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

def base (n : ℕ) : Rule where
  start := 0
  width := 4*n+1
  patch := ∅
  witness := fun _ => blank
  length := 1
  height := 1
  budget := 3*(n+3)

namespace Base
abbrev State := ℕ × Bool
variable {n : ℕ}

def exchange (r : ℕ) (b : Bool) (x : State) : State :=
  if x.2 = b then
    if x.1 % 2 = r then (x.1 / 2, !b) else x
  else (2 * x.1 + r, b)

theorem exchange_sq (r : ℕ) (hr : r < 2) (b : Bool) : Involutive (exchange r b) := by
  rintro ⟨m,t⟩
  cases b <;> cases t <;> simp [exchange] <;> split_ifs <;> simp_all <;> omega

def perm (r : ℕ) (hr : r < 2) (b : Bool) : Equiv.Perm State :=
  ⟨exchange r b, exchange r b, exchange_sq r hr b, exchange_sq r hr b⟩

def σ (i : ℕ) := perm ((i/2)%2) (by omega) (decide (i%2 = 1))

def shared (n : ℕ) : Finset Slot :=
  (Finset.range (n-1)).image fun a => (4+a,true)

theorem shared_mem (a : Slot) :
    a ∈ shared n ↔ 4 ≤ a.1 ∧ a.1 < 4+(n-1) ∧ a.2 = true := by
  obtain ⟨i,b⟩ := a
  simp only [shared,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨j,h,rfl,rfl⟩
    exact ⟨by omega,by omega,rfl⟩
  · rintro ⟨lo,hi,rfl⟩
    exact ⟨i-4,by omega,by omega,rfl⟩

theorem shared_size : (shared n).card = n-1 := by
  unfold shared
  rw [Finset.card_image_of_injective _ (by
    intro i j e
    exact Nat.add_left_cancel (congrArg Prod.fst e)),Finset.card_range]

def label (n : ℕ) (x : State) : Star where
  out := insert ((!x.2).toNat,true) (insert (2+(!x.2).toNat,true) (shared n))
  inc := insert (2*(x.1%2)+x.2.toNat,true) (shared n)
  bit := false

theorem sizes (hn : 2 ≤ n) (x : State) : counts n 0 (label n x) := by
  have h := Bool.toNat_le (!x.2)
  have k := Bool.toNat_le x.2
  simp only [label,counts,ite_true]
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    shared_size] <;>
    (try simp only [Finset.mem_insert,Prod.mk.injEq,shared_mem]) <;> omega

theorem valid (hn : 2 ≤ n) (x : State) : fits (base n) (label n x) := by
  have := Bool.toNat_le (!x.2)
  have := Bool.toNat_le x.2
  constructor <;> intro a ha <;>
    simp only [label,Finset.mem_insert,shared_mem] at ha <;>
    rw [Rule.mem_slots,Rule.stop,base] <;> simp only
  · rcases ha with rfl|rfl|h <;> (try simp only) <;> omega
  · rcases ha with rfl|h <;> (try simp only) <;> omega

theorem sep (x : State) (a : Slot) :
    a ∈ (label n x).out → rev a ∉ (label n x).inc := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [label,Finset.mem_insert,shared_mem,rev]

theorem linked (x : State) (a : Slot) :
    a ∈ (label n x).out ↔ a ∈ (label n (visit σ x (edge a))).inc := by
  obtain ⟨i,b⟩ := a
  cases b
  · simp [label,shared_mem]
  rw [visit_true]
  by_cases h : i < 4
  · obtain ⟨k,b⟩ := x
    interval_cases i <;> cases b <;>
      simp [label,shared_mem,σ,perm,exchange] <;> split_ifs <;> simp_all <;> omega
  · have h₁ := Bool.toNat_le (!x.2)
    have h₂ := Bool.toNat_le ((σ i).symm x).2
    have a : i ≠ (!x.2).toNat := by omega
    have b : i ≠ 2 + (!x.2).toNat := by omega
    have c : i ≠ 2 * (((σ i).symm x).1 % 2) + ((σ i).symm x).2.toNat := by omega
    simp [label,a,b,c]

theorem nonempty (hn : 2 ≤ n) : ∃ z, Legal n 0 (base n) z := by
  let E : Extension State n 0 (fun _ => base n) (base n) := {
    σ := σ
    old := fun _ _ => blank
    legal := fun _ _ h => (Nat.not_lt_zero _ h).elim
    along := fun _ _ _ _ _ => rfl
    fresh := label n
    sizes := sizes hn
    valid := valid hn
    sep := sep
    linked := linked
    landing := fun _ h => (Nat.lt_irrefl _ h).elim }
  exact ⟨_,E.current (by simp [Rule.older,base]) (0,false)⟩

end Base
end Paper7.Recurrent
