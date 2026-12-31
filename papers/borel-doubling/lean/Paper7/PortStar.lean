import Paper7.PortStarReader
import Paper7.PortStarSlots

/-! # Paper 7, §§12.2–12.4. Templates and the continuous parent rule -/

noncomputable section
open Paper7.Barrier Paper7.Threshold
namespace Paper7.TreeGame.Port

namespace Cyclic

variable {n : ℕ} [NeZero n]

theorem inputs (w) (o : Offset n) (i) :
    i ∈ (shape w o).inc ↔ ∃ b j, j < m n b ∧ i = (input n b j o).succ := by
  change i ∈ Finset.univ.image (incoming o) ↔ _
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    by_cases h : j.val = 0
    · exact ⟨false,j.val,by simp [m,h],rfl⟩
    · refine ⟨true,j.val - 1,by simp [m]; omega,?_⟩
      unfold incoming input
      rw [show slot true (j.val - 1) = j.val by simp [slot]; omega]
  · rintro ⟨b,j,hj,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨slot b j,within hj⟩,Finset.mem_univ _,rfl⟩

theorem outputs (w) (o : Offset n) (j : ℕ) (hj : j < up n w) :
    (output n j o).succ ∈ (shape w o).out := by
  have h : j < n+1 ∧ ¬ (heightLabel w = 0 ∧ j = n) := by
    unfold up at hj
    split_ifs at hj <;> omega
  refine Finset.mem_image.mpr ⟨⟨j,h.1⟩,Finset.mem_univ _,?_⟩
  exact ite_eq_right h.2

theorem full (w) (o : Offset n) (hp : 0 < heightLabel w)
    (i) (hi : i ∈ (shape w o).out) : ∃ j, j < up n w ∧ i = (output n j o).succ := by
  have hw : w ≠ [] := by rintro rfl; simp [heightLabel] at hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨j.val,?_,?_⟩
  · rw [up,ite_eq_right hw,ite_eq_right hp.ne']
    exact j.isLt
  · simp [outgoing,hp.ne']

theorem reserve (w) (o : Offset n) (hz : heightLabel w = 0) :
    (0 : Palette n) ∈ (shape w o).out := by
  refine Finset.mem_image.mpr ⟨⟨n,Nat.lt_succ_self n⟩,Finset.mem_univ _,?_⟩
  exact ite_eq_left ⟨hz,rfl⟩

theorem read (w) (o : Offset n) (x : X n) (hw : w ≠ []) (hs : star x = shape w o) :
    ∃ j, j < up n w ∧ turn (output n j o).succ x = Reader.parent x := by
  obtain ⟨hne,hm⟩ := Reader.present (star x)
  have ha : Reader.least (star x) ∈ (shape w o).out := by rwa [← hs]
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp ha
  have h : ¬ (heightLabel w = 0 ∧ j.val = n) := by
    intro hh
    rw [outgoing,ite_eq_left hh] at he
    exact hne he.symm
  rw [outgoing,ite_eq_right h] at he
  refine ⟨j.val,?_,congrArg (fun c => turn c x) he⟩
  rw [up,ite_eq_right hw]
  split <;> omega

def system (n : ℕ) [NeZero n] : Templates n where
  s := shape
  input := input n
  output := output n
  inc := inputs
  out := outputs
  oneIn := one_in
  oneOut := one_out
  full := full
  reserve := reserve
  parent := Reader.parent
  cont := Reader.cont
  moves := Reader.moves
  read := read

end Cyclic

/-- The templates needed by the stationary construction. -/
theorem templates {n : ℕ} (hn : 2 ≤ n) : Nonempty (Templates n) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨Cyclic.system n⟩

end Paper7.TreeGame.Port
