import SparseErrors.Slots
import SparseErrors.LemmaOne

/-! # §3. The priority experiment realizes (5), hence the required transfers -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open Priority Experiment
variable [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- The same finite experiment as in Lemma 1, keeping all intermediate rates
and counting only the slots that actually occur at each tested center. -/
theorem Priority.fixing : Fixing G X := by
  intro R one J h pos hh A ma F mf prob
  let d : Fin J := ⟨0,pos⟩
  let : Nonempty (Fin J) := ⟨d⟩
  obtain ⟨c,mc,uniq⟩ := colors (X := X) R one
  let P := Fin R.card → Fin J
  let H (x : X) (v : X → P) := F x (fun t => slots (R := R) d v t.val)
  have reg (v) (mv : Measurable v) : Measurable fun x => H x v :=
    mf _ (measurable_slots (R := R) d mv)
  have loc (x) (_ : x ∈ A) (v w : X → P) (e : ∀ g ∈ R, v (g • x) = w (g • x)) :
      H x v ↔ H x w := by
    apply iff_of_eq
    apply congrArg (F x)
    funext t
    obtain ⟨g,hg⟩ := key_site t
    unfold slots
    simp only [← hg,e _ g.prop]
  obtain ⟨v,mv,p,g,nn,fst,endp,dec⟩ := successive one ma mc uniq reg loc _ le_rfl
  refine ⟨slots (R := R) d v,measurable_slots d mv,p,g,nn,?_,?_,dec⟩
  · intro x
    rw [fst]
    by_cases a : x ∈ A
    · simp only [masked,H,a,true_and,ite_true]
      rw [independent_slots uniq d x (F x)]
      exact prob_bound _ hh (prob x)
    simp [masked,a,mean,bit]
  · intro x
    rw [endp,last]
    simp [bit,masked,H]
    split_ifs with h
    · exact ite_eq_left h
    exact ite_eq_right h

/-- Lemma 2 with finite bounds independent of both the action and the input sets. -/
theorem lemma2 {B : ℕ → Finset G} (f : LeftFolner B) :
    ∃ q : Bounds G, ∀ (Y : Type) [MulAction G Y] [MeasurableSpace Y]
      [StandardBorelSpace Y] [MeasurableConstSMul G Y], Enlargement q Y := by
  obtain ⟨q,hq⟩ := lemma2_of_labeling f
  exact ⟨q,fun Y _ _ _ _ => hq Y Priority.fixing.labeling⟩

end SparseErrors
