import Paper7.GreedyCover
import Paper7.TreeRadius

/-! # Paper 7, §4.3. Reading the cover from a rooted multigraph -/

noncomputable section
open Function Classical Paper7.Threshold
open Paper7.TreeGame (Star turn generator as_word)
open Paper7.Arrays.Example (Γ)
open Paper2.Marks (walk walk_append)
namespace Paper7.Arrows.Painting

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {u : Rule Y n} (p : Painting u)
    (nl : ∀ a, a.1 ≠ (u a).1)

theorem read (x : Y) (w : List (Palette n)) : (p.tree nl x).val w =
    p.starAt nl (walk p.flip w x) := by
  have e (b : Bool) : (walk p.parity w (x,b)).1 = walk p.flip w x := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change p.flip i (walk p.parity w (x,b)).1 = p.flip i (walk p.flip w x)
      rw [ih]
  exact congrArg (p.starAt nl) (e false)

theorem reroot (i : Palette n) (x : Y) :
    p.tree nl (p.flip i x) = turn i (p.tree nl x) := by
  apply Subtype.ext
  funext w
  change (p.tree nl (p.flip i x)).val w = (p.tree nl x).val (w ++ [i])
  rw [p.read,p.read,walk_append]
  rfl

theorem tree_equivariant (g : Γ n) (x : Y) :
    letI := p.action
    p.tree nl (g • x) = g • p.tree nl x := by
  let := p.action
  obtain ⟨w,rfl⟩ := as_word g
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,mul_smul,mul_smul,p.one_step,p.reroot,ih,
      Paper7.TreeGame.generator_turn]

theorem measurable_star : Measurable (p.starAt nl) := by
  have h : MeasurableEmbedding (fun s : Star n => (s.inc,s.out)) :=
    (measurable_of_finite _).measurableEmbedding (by
      rintro ⟨a,b,_,_,_⟩ ⟨d,e,_,_,_⟩ h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl)
  apply h.measurable_comp_iff.mp
  have mi : Measurable (fun x : Y => fun i => p.col (x,i)) :=
    Measurable.of_eval fun _ => p.borel.comp (measurable_id.prodMk measurable_const)
  have mo : Measurable (fun x : Y => fun j => p.col (u.symm (x,j))) :=
    Measurable.of_eval fun _ => p.borel.comp (u.symm.measurable.comp
      (measurable_id.prodMk measurable_const))
  exact ((measurable_of_finite (fun l : Fin n → Palette n => Finset.univ.image l)).comp mi).prodMk
    ((measurable_of_finite (fun l : Fin (n+1) → Palette n => Finset.univ.image l)).comp mo)

theorem measurable_tree [MeasurableEq Y] : Measurable (p.tree nl) := by
  let : BorelSpace (List (Palette n) → Star n) := Pi.borelSpace
  have h : Continuous (fun x : Paper7.TreeGame.X n => x.val) := continuous_subtypeVal
  have emb := (h.isClosedEmbedding Subtype.val_injective).measurableEmbedding
  apply emb.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro w
  change Measurable (fun y => (p.tree nl y).val w)
  simp only [read]
  apply (p.measurable_star nl).comp
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact (p.measurable_flip i).comp ih

end Paper7.Arrows.Painting
