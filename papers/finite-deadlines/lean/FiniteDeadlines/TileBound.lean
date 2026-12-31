import FiniteDeadlines.Copies
import LampDimension.Tiles

/-! # §3.3. A partition into tiles using one more shift than coordinates -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open LampDimension.Strip
variable {m : ℕ}

theorem color (s : ℤ) (x : Grid m) : ∃ i : Fin (m+1),
    ∀ j, x.toAdd j / s % ((m:ℤ)+1) ≠ (i.val : ℤ) := by
  by_contra! bad
  choose j e using bad
  have inj : Function.Injective j := by
    intro i k h
    have a := e i
    rw [h,e k] at a
    omega
  simpa using Fintype.card_le_of_injective j inj

theorem upper (B : Balls (Grid m)) : AsdimGroup B m := by
  intro r _
  obtain ⟨n,lim⟩ := upper_box ((B.K (r+r)).finite_toSet.image Multiplicative.toAdd)
  let s := (n:ℤ)+1
  let k := (m:ℤ)+1
  have sp : 0 < s := by unfold s;omega
  have kp : 0 < k := by unfold k;omega
  choose i hi using color (m := m) s
  let id (x : Grid m) := ((i x).val : ℤ)
  let addr (x : Grid m) (j : Fin m) := piece s k (id x) (x.toAdd j)
  let R := Setoid.ker i ⊓ Setoid.ker addr
  obtain ⟨u,_,h⟩ := box_radius B (grid m).f (k*s)
  refine ⟨R,u,?_,fun x => ?_⟩
  · rintro x y ⟨e,(a : addr x = addr y)⟩
    refine ⟨(grid m).f (y.toAdd-x.toAdd),h _ ?_,?_⟩
    · intro j
      have b := congrFun a j
      unfold addr at b
      rw [show id x = id y from congrArg (fun z : Fin (m+1) => (z.val : ℤ)) e] at b
      exact width sp kp b
    change (grid m).f _ * (grid m).f x.toAdd = _
    rw [← (grid m).add,sub_add_cancel]
    rfl
  refine le_trans (overlap_of_labels R _ i Set.univ (fun _ _ => trivial) ?_) (by simp)
  intro y hy z hz eq
  refine ⟨eq,show addr y = addr z from ?_⟩
  obtain ⟨g,hg,a⟩ := Balls.tri (Balls.rev (show B.close r x y from hy)) hz
  have e : g.toAdd + y.toAdd = z.toAdd := congrArg Multiplicative.toAdd a
  funext j
  have b := lim _ ⟨g,hg,rfl⟩ j
  have move : |z.toAdd j-y.toAdd j| ≤ s := by
    rw [← e,Pi.add_apply,add_sub_cancel_right]
    exact b.le.trans (by unfold s;omega)
  unfold addr id
  rw [eq]
  exact connected sp kp (by positivity) (by unfold k;omega)
    (eq ▸ hi y j) (hi z j) move

end Lattice
end FiniteDeadlines
