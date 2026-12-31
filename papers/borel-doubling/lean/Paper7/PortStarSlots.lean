import Paper7.PortStarBase

/-! # Paper 7, §12.2. The cyclic palette

Color zero is the reserved outlet at height zero. On the other 4n colors
use offsets in a cyclic group. Incoming indices are 0 through n-1,
outgoing indices start at n. The unused portion stays absent from the star.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold
namespace Paper7.TreeGame.Port

namespace Cyclic

variable {n : ℕ} [NeZero n]

def slot (b : Bool) (j : ℕ) := if b then j + 1 else j

def rotate (n : ℕ) [NeZero n] (k : ℕ) : Equiv.Perm (Offset n) :=
  Equiv.addLeft (Fin.ofNat (4*n) k)

def input (n : ℕ) [NeZero n] (b : Bool) (j : ℕ) := rotate n (slot b j)
def output (n : ℕ) [NeZero n] (j : ℕ) := rotate n (n+j)

theorem rotate_eq (o : Offset n) {i j : ℕ} (hi : i < 4*n) (hj : j < 4*n)
    (h : rotate n i o = rotate n j o) : i = j := by
  change Fin.ofNat (4*n) i + o = Fin.ofNat (4*n) j + o at h
  have e := congrArg Fin.val (add_right_cancel h)
  change i % (4*n) = j % (4*n) at e
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at e

theorem within {b j} (h : j < m n b) : slot b j < n := by
  have hn := NeZero.ne n
  cases b <;> simp [m,slot] at h ⊢ <;> omega

theorem one_in (o : Offset n) (b : Bool) (j : ℕ) (b' : Bool) (j' : ℕ)
    (h : j < m n b) (h' : j' < m n b') (e : input n b j o = input n b' j' o) :
    b = b' ∧ j = j' := by
  have ha := within h
  have hb := within h'
  have eq := rotate_eq o (i := slot b j) (j := slot b' j') (by omega) (by omega) e
  cases b <;> cases b' <;> simp [m,slot] at h h' eq ⊢ <;> omega

theorem one_out (o : Offset n) (j j' : ℕ) (h : j < n+1) (h' : j' < n+1)
    (e : output n j o = output n j' o) : j = j' := by
  have hn := NeZero.ne n
  exact Nat.add_left_cancel (rotate_eq o (i := n+j) (j := n+j') (by omega) (by omega) e)

def incoming (o : Offset n) (j : Fin n) := (rotate n j.val o).succ

def outgoing (w : List Bool) (o : Offset n) (j : Fin (n+1)) : Palette n :=
  if heightLabel w = 0 ∧ j.val = n then 0 else (output n j.val o).succ

theorem incoming_inj (o : Offset n) : Function.Injective (incoming o) := by
  intro j k h
  exact Fin.ext (rotate_eq o (i := j.val) (j := k.val) (by omega) (by omega)
    (Fin.succ_inj.mp h))

theorem outgoing_inj (w) (o : Offset n) : Function.Injective (outgoing w o) := by
  intro j k e
  unfold outgoing at e
  split_ifs at e with hj hk
  · exact Fin.ext (hj.2.trans hk.2.symm)
  · exact (Fin.succ_ne_zero _ e.symm).elim
  · exact (Fin.succ_ne_zero _ e).elim
  · exact Fin.ext (one_out o _ _ j.isLt k.isLt (Fin.succ_inj.mp e))

theorem distinct (w) (o : Offset n) (j k) : incoming o j ≠ outgoing w o k := by
  intro e
  have hn := NeZero.ne n
  unfold incoming outgoing at e
  split at e
  · exact Fin.succ_ne_zero _ e
  · have eq := rotate_eq o (i := j.val) (j := n+k.val) (by omega) (by omega)
      (Fin.succ_inj.mp e)
    omega

def shape (w : List Bool) (o : Offset n) : Star n where
  inc := Finset.univ.image (incoming o)
  out := Finset.univ.image (outgoing w o)
  sizeIn := by rw [Finset.card_image_of_injective _ (incoming_inj o)]; simp
  sizeOut := by rw [Finset.card_image_of_injective _ (outgoing_inj w o)]; simp
  sep := by
    apply Finset.disjoint_left.mpr
    intro c hi ho
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp ho
    exact distinct w o j k e.symm

end Cyclic
end Paper7.TreeGame.Port
