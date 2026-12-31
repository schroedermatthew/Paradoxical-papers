import Paper7.FineCutDecorEncode

/-! # Paper 7 §11.2. The array games realize every simple edge

The extra bundle indices and auxiliary side data impose no restriction
on the arrays obtained from a play. Equivariance of the readback proves
this at every coordinate, including those beyond the distinguished edge.
-/

noncomputable section
open Paper7.Threshold Paper7.Ranks Paper2.EdgeGame Set Function
open Paper7.Arrays.Example (Alphabet T Γ step step_mul_self)
open Paper2.Marks (walk walk_append)
namespace Paper7.TreeGame.Fine.Decor
variable {n : ℕ} [NeZero n]

namespace Encode

def advance (i : Palette n) (z : T n × Bool) := (Array.shift i z.1,!z.2)

def lift (y : T n) (b : Bool) : (rules n).Tree :=
  (rules n).fromAction advance (fun z => (decorate z.1,z.2)) (fun _ => false)
    (fun i z => by simp [advance,Array.twice]) (fun _ _ h => (h trivial).elim)
    (fun i z _ => ⟨trivial,show (!z.2) ≠ z.2 by simp,opp z.1 i⟩) (y,b)

theorem turn_lift (i : Palette n) (y : T n) (b : Bool) :
    (rules n).turn i (lift y b) = lift (Array.shift i y) (!b) := by
  apply Subtype.ext
  funext w
  rw [(rules n).turn_eval]
  simp only [lift,Paper2.Rooted.Rules.fromAction,walk_append]
  rfl

def space (y : T n) := forget (lift y true)

theorem no_side (y : T n) (b : Bool) : forget (lift y b) = space y := by
  apply Subtype.ext
  funext w
  have e (u : List (Palette n)) : (walk advance u (y,b)).1 =
      (walk advance u (y,true)).1 := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      exact congrArg (Array.shift i) ih
  exact congrArg decorate (e w)

theorem action (g : Γ n) (y : T n) : g • space y = space (g • y) := by
  obtain ⟨w,rfl⟩ := as_word g
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,mul_smul,mul_smul,ih,generator_turn]
    rw [space,turn_forget,turn_lift,no_side]
    rfl

theorem read (y : T n) (i : Fin n) : code (space y,i) = y.val 1 i := by
  have h : dst (stepOf (input y i) • space y) (code (space y,i)).2 = input y i :=
    rule_spec stepOf src dst link (space y,i)
  rw [action] at h
  change output (stepOf (input y i) • y) (code (space y,i)).2 = input y i at h
  exact Prod.ext rfl ((output _).injective (h.trans (carried y i).symm))

theorem readback (y : T n) : array (space y) = y := by
  apply Subtype.ext
  funext g i
  change code (g⁻¹ • space y,i) = y.val g i
  rw [action,read,Arrays.shift,inv_inv,mul_one]

theorem surjective : Surjective (array (n := n)) := fun y => ⟨_,readback y⟩

end Encode

open Encode in
theorem realize (i : Palette n) (y : T n) (h : Array.changeAt i y = -1) :
    ∃ a b, (presentation n).atHead i a b = y := by
  let x := lift (Array.shift i y) false
  have e : (rules n).turn i x = lift y true := by
    unfold x
    rw [turn_lift,Array.twice]
    rfl
  have hs : (rules n).star x ∈ (kinds n).src i := ⟨(incident h).2,rfl⟩
  have ht : (rules n).star ((rules n).turn i x) ∈ (kinds n).tgt i := by
    rw [e]
    exact ⟨(incident h).1,rfl⟩
  obtain ⟨p,hp⟩ := (kinds n).realize_tree (extend n) i x hs ht
  refine ⟨p.1,p.2,?_⟩
  change array (forget ((rules n).turn i (((kinds n).rounds (extend n)).tree i p))) = y
  rw [hp,e]
  exact readback y

theorem range_game (i : Palette n) :
    range (uncurry ((presentation n).atHead i)) = {y | Array.changeAt i y = -1} := by
  ext y
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact (presentation n).simple i a b
  · intro h
    obtain ⟨a,b,hab⟩ := realize i y h
    exact ⟨(a,b),hab⟩

end Paper7.TreeGame.Fine.Decor
