import Paper7.PatchBase
import Paper7.TreeRadius
import Paper7.AutoPull

/-! # Paper 7, §11.1. Array models on the rooted space

A finite collection of Borel involutions on the rooted space can act
differently from the original re-rootings. Each is required to be given
by a finite list of old moves. Its array recording then pulls arbitrary
finite-move self-injections back to the original action. -/

noncomputable section
open Set Function Classical
open Paper7.Arrows (Rule)
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self step_generates gen Factor)
open Paper7.TreeGame (X)
namespace Paper7.Patch

structure Model (n : ℕ) where
  u : Rule (X n) n
  d : X n × Fin n → Alphabet n
  q : Alphabet n → X n → X n
  S : Finset (Γ n)
  md : Measurable d
  mq : ∀ i, Measurable (q i)
  inv : ∀ i, Involutive (q i)
  atZero : ∀ x, q 0 x = x
  eq : ∀ a, q (d a) a.1 = (u a).1
  bounded : ∀ i x, Lists.Allowed S x (q i x)

namespace Model
variable {n : ℕ} (P : Model n)

def factor (i : Fin (4*n+1)) : Factor →* Equiv.Perm (X n) where
  toFun a := if a = 1 then 1 else ⟨P.q i.succ,P.q i.succ,P.inv _,P.inv _⟩
  map_one' := by simp
  map_mul' a b := by
    have cases2 : ∀ v : Factor, v = 1 ∨ v = gen := by decide
    have h : gen * gen = 1 := by decide
    have he : gen ≠ 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp [h,he]
    ext x : 1
    exact (P.inv i.succ x).symm

def act : Γ n →* Equiv.Perm (X n) := Monoid.CoprodI.lift P.factor

theorem step_act (i : Alphabet n) (x : X n) : P.act (step n i) x = P.q i x := by
  cases i using Fin.cases with
  | zero => simp [step,P.atZero]
  | succ j =>
    simp [step,act,Monoid.CoprodI.lift_of,factor,show gen ≠ 1 by decide]
    rfl

theorem measurable_act (g : Γ n) : Measurable (P.act g) := by
  obtain ⟨w,rfl⟩ := step_generates n g
  induction w with
  | nil => simp; exact measurable_id
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,map_mul]
    have e : (P.act (step n i) : X n → X n) = P.q i := funext (P.step_act i)
    exact (e.symm ▸ P.mq i : Measurable (P.act (step n i))).comp ih

def label : Code (Alphabet n) (X n) n (n+1) := fun a => (P.d a,(P.u a).2)

theorem legal :
    letI := MulAction.compHom (X n) P.act
    Bijective (dispatch (Arrays.actionCode (step n) P.label)) := by
  let := MulAction.compHom (X n) P.act
  have e : dispatch (Arrays.actionCode (step n) P.label) = P.u := by
    funext a
    exact Prod.ext ((P.step_act _ _).trans (P.eq a)) rfl
  rw [e]
  exact P.u.bijective

def record : X n → T n :=
  letI := MulAction.compHom (X n) P.act
  Arrays.record (step n) P.label P.legal

theorem equivariant (g : Γ n) (x : X n) : P.record (P.act g x) = g • P.record x := by
  let := MulAction.compHom (X n) P.act
  exact Arrays.equivariant (step n) P.label P.legal g x

theorem read (x : X n) (g : Γ n) (i : Fin n) :
    (P.record x).val g i = P.label (P.act g⁻¹ x,i) := rfl

theorem measurable_record : Measurable P.record := by
  let := Arrays.Example.countable n
  let : BorelSpace (Fin n → Alphabet n × Fin (n+1)) := Pi.borelSpace
  let : BorelSpace (Arrays.Raw (Γ n) (Alphabet n) n) := Pi.borelSpace
  have h : Continuous (fun a : T n => a.val) := continuous_subtypeVal
  have emb := (h.isClosedEmbedding Subtype.val_injective).measurableEmbedding
  apply emb.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro g
  apply Measurable.of_eval
  intro i
  exact (P.md.prodMk P.u.measurable.snd).comp ((P.measurable_act g⁻¹).prodMk (measurable_const (a := i)))

theorem old_moves (g : Γ n) :
    ∃ F : Finset (Γ n), ∀ x, Lists.Allowed F x (P.act g x) := by
  obtain ⟨w,rfl⟩ := step_generates n g
  induction w with
  | nil => exact ⟨{1},fun x => ⟨1,Finset.mem_singleton_self _,by simp⟩⟩
  | cons i w ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨Finset.image₂ (· * ·) P.S F,fun x => ?_⟩
    obtain ⟨t,ht,et⟩ := hF x
    obtain ⟨r,hr,er⟩ := P.bounded i (P.act (w.map (step n)).prod x)
    refine ⟨r*t,Finset.mem_image₂.mpr ⟨r,hr,t,ht,rfl⟩,?_⟩
    simp only [mul_smul,et,er,List.map_cons,List.prod_cons,map_mul,Equiv.Perm.mul_apply,P.step_act]

end Model
end Paper7.Patch
