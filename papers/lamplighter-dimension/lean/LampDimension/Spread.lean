import LampDimension.Walk
import LampDimension.Tickets

/-! §3. Every core ticket is available at every neighbor, even with stabilizers. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}
variable {X : Type} [MulAction W X] {g : W}

theorem Push.cards (a : Push m h r s g) :
    (desc m h r).card ≤ (desc m (h+s) (r+s)).card := by
  obtain ⟨F,inj,act⟩ := a
  exact card_le_card_of_injOn F (fun i hi => (act i hi).1) inj.injOn

theorem Push.sub (a : Push m h r s g) (x : X) (H : ℕ) :
    tickets H (desc m h r) (g • x) ⊆ tickets H (desc m (h+s) (r+s)) x := by
  obtain ⟨F,inj,act⟩ := a
  intro z hz
  rw [mem_tickets]
  apply lt_of_lt_of_le (mem_tickets.mp hz)
  apply card_le_card_of_injOn F _ inj.injOn
  intro i hi
  obtain ⟨u,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(act i u).1,by rw [land,(act i u).2,mul_smul]; exact t⟩

theorem inner {x : X} (w : short s g) (le : h+s ≤ m) :
    tickets H (desc m h r) x ⊆ tickets H (desc m (h+s) (r+s)) (g • x) := by
  simpa only [inv_smul_smul] using
    (push_word (r := r) (short_inverse w) le).sub (g • x) H

theorem nested {x : X} (le : h+s ≤ m) :
    tickets H (desc m h r) x ⊆ tickets H (desc m (h+s) (r+s)) x := by
  simpa using (push_word (r := r) (short_one s) le).sub x H

theorem positive (m h r : ℕ) : 0 < (desc m h r).card := by
  rw [desc_card]
  exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))

end LampDimension.Routes
