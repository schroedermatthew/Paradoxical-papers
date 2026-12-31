import Paper7.MarkTable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Paper 7, §14.4. Borel domains of finite tables

Each table uses finitely many basic open tests. The domains are countable
unions over finite lists of group coordinates. Every supported point
points within the very same domain.
-/

noncomputable section
open Function Set Classical Paper7.Layer TopologicalSpace
namespace Paper7.MarksGame.Table
variable {X I G H : Type} [Group G] [Group H]

section Tests
variable [TopologicalSpace X] [SecondCountableTopology X] [T1Space X] [Nonempty I]
abbrev Tests (X I : Type) [TopologicalSpace X] [SecondCountableTopology X] :=
  List (countableBasis X × I)

def run : Tests X I → X → I
  | [] => fun _ => Classical.arbitrary I
  | (A,i)::t => fun x => if x ∈ A.val then i else run t x

theorem test_match (f : X → I) {s : Set X} (hs : s.Finite) :
    ∃ t : Tests X I, EqOn f (run t) s := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨[],fun _ m => m.elim⟩
  | @insert a s ha hs ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨U,hU,ua,us⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
      (hs.isClosed.isOpen_compl.mem_nhds (show a ∈ sᶜ from ha))
    refine ⟨(⟨U,hU⟩,f a)::t,?_⟩
    rintro x (rfl|hx)
    · simp [run,ua]
    · have u : x ∉ U := fun e => us e hx
      simpa [run,u] using h hx

omit [T1Space X] in
theorem run_measurable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace I]
    (t : Tests X I) : Measurable (run t) := by
  induction t with
  | nil => exact measurable_const
  | cons p t ih =>
    rcases p with ⟨A,i⟩
    exact Measurable.ite (isOpen_of_mem_countableBasis A.property).measurableSet
      measurable_const ih
end Tests

variable (j : I → H →* G) (f : (G → Cantor) → I)

theorem follow_inside (x : G → Cantor) (hx : Domain j f x) :
    ∃ a : H, a ≠ 1 ∧ Domain j f (shift (j (f x) a) x) ∧
      (shift (j (f x) a) x = x ∨ f (shift (j (f x) a) x) ≠ f x) := by
  obtain ⟨s,fin,sub,m,v⟩ := hx
  obtain ⟨a,ha,k,h⟩ := v x m
  refine ⟨a,ha,⟨s,fin,?_,k,v⟩,h⟩
  intro z hz
  obtain ⟨g,rfl⟩ := sub hz
  exact ⟨g * (j (f x) a)⁻¹,by simp only [← shift_mul,inv_mul_cancel_right]⟩

private def good (t : Finset G) (x : G → Cantor) : Prop :=
  ∀ g ∈ t, ∃ a : H, a ≠ 1 ∧ ∃ b ∈ t,
    shift (j (f (shift g x)) a) (shift g x) = shift b x ∧
      (shift b x = shift g x ∨ f (shift b x) ≠ f (shift g x))

theorem dom_iff (x : G → Cantor) :
    Domain j f x ↔ ∃ t : Finset G, 1 ∈ t ∧ good j f t x := by
  constructor
  · rintro ⟨s,fin,sub,m,v⟩
    choose! l hl using fun y hy => sub (show y ∈ s from hy)
    let t := insert 1 (fin.toFinset.image l)
    have k (g : G) (hg : g ∈ t) : shift g x ∈ s := by
      rcases Finset.mem_insert.mp hg with rfl|h
      · rwa [shift_one]
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      have my := fin.mem_toFinset.mp hy
      exact (show shift (l y) x = y from hl y my).symm ▸ my
    refine ⟨t,Finset.mem_insert_self _ _,fun g hg => ?_⟩
    obtain ⟨a,ha,hb,h⟩ := v _ (k g hg)
    let z := shift (j (f (shift g x)) a) (shift g x)
    have eq : shift (l z) x = z := hl z hb
    exact ⟨a,ha,l z,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr hb)),eq.symm,by rw [eq];exact h⟩
  · rintro ⟨t,m,v⟩
    refine ⟨(fun g => shift g x) '' (t : Set G),t.finite_toSet.image _,image_subset_range _ _,
      ⟨1,m,shift_one _⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨a,ha,b,hb,e,h⟩ := v g hg
    exact ⟨a,ha,⟨b,hb,e.symm⟩,by dsimp only;rw [e];exact h⟩

variable [Countable G] [Countable H] [Countable I] [MeasurableSpace I]
  [MeasurableSingletonClass I]

theorem domain_measurable (hf : Measurable f) : MeasurableSet {x | Domain j f x} := by
  have sh (g : G) := (continuous_shift g).measurable
  have step (g : G) (a : H) :
      Measurable (fun x => shift (j (f (shift g x)) a) (shift g x)) := by
    have m : Measurable (fun p : I × (G → Cantor) => shift (j p.1 a) p.2) :=
      measurable_from_prod_countable_right fun i => sh (j i a)
    exact m.comp ((hf.comp (sh g)).prodMk (sh g))
  simp only [dom_iff,good,ofPred_exists,ofPred_forall,ofPred_and,ofPred_or]
  refine MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter ?_
  refine MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.iUnion fun a => (MeasurableSet.iInter fun _ => MeasurableSet.const _).inter ?_
  refine MeasurableSet.iUnion fun b => (MeasurableSet.const _).inter ?_
  exact (measurableSet_eq_fun (step g a) (sh b)).inter
    ((measurableSet_eq_fun (sh b) (sh g)).union
      (measurableSet_eq_fun (hf.comp (sh b)) (hf.comp (sh g))).compl)

end Paper7.MarksGame.Table
