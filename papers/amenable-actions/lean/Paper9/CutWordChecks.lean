import Paper9.CutMotion
import Paper9.MeanCyclic

/-! §3.1. Four copies of a point go into three rows on two sheets.
The group motion must change the base point even after projection. -/
open Set
namespace Paper9.Cut.WordChecks

abbrev G := Equiv.Perm Bool
def flip : G := Equiv.swap false true
def A : Set (Bool × Bool) := {(false,false)}
def B : Set (Bool × Bool) := {x | x.1 = true}

private def action (i : Fin 4) : (G × Equiv.Perm Bool) × Fin 3 :=
  ((flip,if i.val < 2 then 1 else flip),⟨i.val % 2,by omega⟩)

private theorem separate : ∀ i j, (action i).2 = (action j).2 →
    (action i).1.2 false = (action j).1.2 false → i = j := by decide

def input : Chart (G × Equiv.Perm Bool) IsClopen A B (Fin 4) (Fin 3) where
  step i _ := action i
  read _ := ⟨Set.toFinite _,fun _ => ⟨isClosed_discrete _,isOpen_discrete _⟩⟩
  into := by
    rintro i x (rfl : x = (false,false))
    exact Equiv.swap_apply_left _ _
  inj := by
    rintro i j x y (rfl : x = (false,false)) (rfl : y = (false,false)) r s
    exact ⟨separate i j r (congrArg Prod.snd s),rfl⟩

/-- The word bound applies to a nonempty input. No output on this
source can have length zero, since it must take false to true. -/
theorem nonempty_word :
    ∃ q : Chart (G × Equiv.Perm Bool) IsClopen A B (Fin 1) (Fin 1),
      ∃ w : List G, 0 < w.length ∧ w.length ≤ 3025 ∧
        (∀ t ∈ w, t = flip ∨ t⁻¹ = flip) ∧ w.prod = (q.step 0 (false,false)).1.1 := by
  have : ContinuousConstSMul G Bool := ⟨fun _ => continuous_of_discreteTopology⟩
  obtain ⟨q,h⟩ := four_three_word_bound (S := {flip}) Amenable.of_finite clopen_law
    ⟨isClosed_discrete _,isOpen_discrete _⟩ ⟨isClosed_discrete _,isOpen_discrete _⟩
    input (fun _ _ _ => rfl)
  obtain ⟨w,b,a,e⟩ := h 0 (false,false)
  refine ⟨q,w,?_,b,a,e⟩
  have eq : (q.step 0 (false,false)).1.1 false = true := q.into 0 _ rfl
  rw [← e] at eq
  cases w with
  | nil => exact Bool.false_ne_true eq |>.elim
  | cons => exact Nat.succ_pos _

end Paper9.Cut.WordChecks
