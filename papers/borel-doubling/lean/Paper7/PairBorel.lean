import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Paper7.PairRegular

/-!
# Paper 7, §§8.1–8.2. Borel word choices

Measurability is tested on individual fibres of a countable set of possible labels.
This avoids any convention about measurable spaces on optional moves and finite tables.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {I J X Y Z : Type*} [MeasurableSpace X]

/-- For a countable alphabet this is measurability with the discrete σ-algebra. -/
def BorelChoice (f : X → Y) : Prop := ∀ y, MeasurableSet {x | f x = y}

theorem BorelChoice.comp {f : X → Y} [Countable Y] (hf : BorelChoice f) (t : Y → Z) :
    BorelChoice (t ∘ f) := by
  intro y
  have eq : {x | (t ∘ f) x = y} = ⋃ i : Y, ⋃ (_ : t i = y), {x | f x = i} := by
    ext; simp [and_comm]
  rw [eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i

theorem BorelChoice.pre {f : X → Y} {g : X → X} (hf : BorelChoice f) (hg : Measurable g) :
    BorelChoice (f ∘ g) := fun y => hg (hf y)

theorem BorelChoice.prod {f : X → Y} {g : X → Z} (hf : BorelChoice f) (hg : BorelChoice g) :
    BorelChoice (fun x => (f x, g x)) := by
  intro p
  have eq : {x | (f x, g x) = p} = {x | f x = p.1} ∩ {x | g x = p.2} := by
    ext; simp [Prod.ext_iff]
  rw [eq]
  exact (hf _).inter (hg _)

theorem borel_table [Countable J] (f : X → J → Y)
    (h : ∀ i, BorelChoice (fun x => f x i)) : BorelChoice f := by
  intro p
  have eq : {x | f x = p} = ⋂ i, {x | f x i = p i} := by ext; simp [funext_iff]
  rw [eq]
  exact MeasurableSet.iInter fun i => h i _

theorem borel_limit {f : X → Y} {u : ℕ → X → Y} (hu : ∀ n, BorelChoice (u n))
    (hh : ∀ x, ∀ᶠ n in atTop, u n x = f x) : BorelChoice f := by
  intro y
  have eq : {x | f x = y} = ⋃ n : ℕ, ⋂ k : ℕ, ⋂ (_ : n ≤ k), {x | u k x = y} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨l, hl⟩ := eventually_atTop.mp (hh x)
    constructor
    · exact fun he => ⟨l, fun k hk => (hl k hk).trans he⟩
    · rintro ⟨n, hn⟩
      exact (hl (max n l) (le_max_right _ _)).symm.trans (hn _ (le_max_left _ _))
  rw [eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => hu k _

variable [Fintype I] [LinearOrder I]

theorem stage_borel (g : I → X ≃ X) (hg : ∀ i, Measurable (g i).symm)
    (a : X → I) (ha : BorelChoice a) (n : ℕ) : BorelChoice (stage g a n) := by
  induction n with
  | zero =>
    intro y
    by_cases hy : (∅ : Finset I) = y <;> simp [stage, hy]
  | succ n ih =>
    exact (borel_table (fun x i => (a ((g i).symm x), stage g a n ((g i).symm x)))
      (fun i => (ha.prod ih).pre (hg i))).comp readStage

theorem pairing_borel (g : I → X ≃ X) (hg : ∀ i, Measurable (g i))
    (hg' : ∀ i, Measurable (g i).symm) (a : X → I) (ha : BorelChoice a)
    (r : X → ℕ) (hr : ∀ x, r x < r (parent g a x)) :
    ∃ w : X → Word I, BorelChoice w ∧ Measurable (fun x => eval g (w x) x) ∧
      Function.Involutive (fun x => eval g (w x) x) ∧ ∀ x, eval g (w x) x ≠ x := by
  have h : ∀ i, Measurable (go g i) := by rintro (_ | i); exact measurable_id; exact hg i
  have h' : ∀ i, Measurable (back g i) := by rintro (_ | i); exact measurable_id; exact hg' i
  let w := route g a (oddChildren g a)
  have hw : BorelChoice w := by
    apply borel_limit _ (route_limit g a r hr (fun _ => a) (fun _ => Eventually.of_forall fun _ => rfl))
    intro n
    exact (ha.prod (borel_table (fun x i => stage g a n (go g i x))
      (fun i => (stage_borel g hg' _ ha n).pre (h i)))).comp readRoute
  refine ⟨w, hw, ?_, pairing g a r hr⟩
  intro s hs
  have eq : (fun x => eval g (w x) x) ⁻¹' s =
      ⋃ j : Word I, {x | w x = j} ∩ eval g j ⁻¹' s := by ext; simp
  rw [eq]
  exact MeasurableSet.iUnion fun j => (hw j).inter (((h' j.2).comp (h j.1)) hs)

end Paper7.Pairing

