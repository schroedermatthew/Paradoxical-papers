import Paper7.GreedyInvolutions
import Paper7.TestActions

/-! # Paper 7, §4.2. From a colored Borel bijection to the array space -/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ gen Factor Alphabet step T)
open Paper7.TreeGame (generator as_word)
namespace Paper7.Arrows.Painting

variable {n : ℕ} {X : Type} [MeasurableSpace X] {u : Rule X n} (p : Painting u)

def rep (i : Palette n) : Factor →* Equiv.Perm X where
  toFun a := if a = 1 then 1 else ⟨p.flip i,p.flip i,p.involution i,p.involution i⟩
  map_one' := by simp
  map_mul' a b := by
    have cases2 : ∀ v : Factor, v = 1 ∨ v = gen := by decide
    have h : gen * gen = 1 := by decide
    have he : gen ≠ 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp [h,he]
    ext x : 1
    exact (p.involution i x).symm

@[instance_reducible] def action : MulAction (Γ n) X := MulAction.compHom X (Monoid.CoprodI.lift p.rep)

theorem one_step (i : Palette n) (x : X) :
    letI := p.action
    generator i • x = p.flip i x := by
  change (Monoid.CoprodI.lift p.rep (generator i)) x = _
  simp [generator,step,Monoid.CoprodI.lift_of,rep,show gen ≠ 1 by decide]
  rfl

def label : Code (Alphabet n) X n (n+1) := fun a => ((p.col a).succ,(u a).2)
theorem legal :
    letI := p.action
    Bijective (dispatch (Arrays.actionCode (step n) p.label)) := by
  let := p.action
  have e : dispatch (Arrays.actionCode (step n) p.label) = u := by
    funext a
    refine Prod.ext ?_ rfl
    change generator (p.col a) • a.1 = (u a).1
    rw [p.one_step]
    exact p.swaps a false
  rw [e]
  exact u.bijective

def array : X → T n :=
  letI := p.action
  Arrays.record (step n) p.label p.legal

theorem equivariant (g : Γ n) (x : X) :
    letI := p.action
    p.array (g • x) = g • p.array x := by
  let := p.action
  exact Arrays.equivariant (step n) p.label p.legal g x

variable [MeasurableEq X]

theorem measurable_move (g : Γ n) :
    letI := p.action
    Measurable (fun x : X => g • x) := by
  let := p.action
  obtain ⟨w,rfl⟩ := as_word g
  induction w with
  | nil => simp only [List.map_nil,List.prod_nil,one_smul]; exact measurable_id
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,mul_smul,p.one_step]
    exact (p.measurable_flip i).comp ih

theorem measurable_array : Measurable p.array := by
  let := p.action
  let := Arrays.Example.countable n
  have lab : Measurable p.label :=
    ((measurable_of_finite Fin.succ).comp p.borel).prodMk u.measurable.snd
  let : BorelSpace (Fin n → Alphabet n × Fin (n+1)) := Pi.borelSpace
  let : BorelSpace (Arrays.Raw (Γ n) (Alphabet n) n) := Pi.borelSpace
  have h : Continuous (fun a : T n => a.val) := continuous_subtypeVal
  have emb := (h.isClosedEmbedding Subtype.val_injective).measurableEmbedding
  apply emb.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro g
  apply Measurable.of_eval
  intro i
  exact lab.comp ((p.measurable_move g⁻¹).prodMk (measurable_const (a := i)))

end Paper7.Arrows.Painting
