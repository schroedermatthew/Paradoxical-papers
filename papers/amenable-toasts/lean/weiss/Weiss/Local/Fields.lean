import FOne.Base

/-! # Finite families of measurable observations

We use insertion and measurable case splits to enumerate finite, possibly
repeated observations. This also works one level up, for the powerset of
a family of tests. It avoids a measurable structure on arbitrary finsets.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local

variable {Y V W : Type*} [MeasurableSpace Y]

/-- A finite family built from observations satisfying `M`. -/
inductive Family (M : (Y → V) → Prop) : (Y → Finset V) → Prop
  | nil : Family M (fun _ => ∅)
  | ins {a : Y → V} {s : Y → Finset V} (ha : M a) (hs : Family M s) :
      Family M (fun y => insert (a y) (s y))
  | branch {p : Y → Prop} [DecidablePred p] {s t : Y → Finset V}
      (hp : MeasurableSet {y | p y}) (hs : Family M s) (ht : Family M t) :
      Family M (fun y => if p y then s y else t y)

namespace Family
variable {M : (Y → V) → Prop} {N : (Y → W) → Prop} {s t : Y → Finset V}

theorem single {a : Y → V} (ha : M a) : Family M (fun y => {a y}) := by
  simpa using (ins ha nil)

theorem union (hs : Family M s) (ht : Family M t) :
    Family M (fun y => s y ∪ t y) := by
  induction hs with
  | nil => simpa
  | ins ha _ ih => simpa only [insert_union] using ins ha ih
  | branch hp _ _ ih ik =>
    convert branch hp ih ik using 1
    funext y
    dsimp only
    split <;> rfl

theorem biUnion {f : Y → V → Finset W} (hs : Family M s)
    (hf : ∀ a, M a → Family N (fun y => f y (a y))) :
    Family N (fun y => (s y).biUnion (f y)) := by
  induction hs with
  | nil => simpa using (nil (M := N))
  | ins ha _ ih => simpa only [biUnion_insert] using (hf _ ha).union ih
  | branch hp _ _ ih ik =>
    convert branch hp ih ik using 1
    funext y
    dsimp only
    split <;> rfl

theorem image {f : Y → V → W} (hs : Family M s)
    (hf : ∀ a, M a → N (fun y => f y (a y))) :
    Family N (fun y => (s y).image (f y)) := by
  induction hs with
  | nil => simpa using (nil (M := N))
  | ins ha _ ih => simpa only [image_insert] using ins (hf _ ha) ih
  | branch hp _ _ ih ik =>
    convert branch hp ih ik using 1
    funext y
    dsimp only
    split <;> rfl

theorem filter {p : Y → V → Prop} [∀ y, DecidablePred (p y)] (hs : Family M s)
    (hp : ∀ a, M a → MeasurableSet {y | p y (a y)}) :
    Family M (fun y => (s y).filter (p y)) := by
  induction hs with
  | nil => simpa using (nil (M := M))
  | ins ha _ ih => simpa only [filter_insert] using branch (hp _ ha) (ins ha ih) ih
  | branch hp' _ _ ih ik =>
    convert branch hp' ih ik using 1
    funext y
    dsimp only
    split <;> rfl

theorem powerset (hs : Family M s) : Family (Family M) (fun y => (s y).powerset) := by
  induction hs with
  | nil => simpa using (single (nil (M := M)))
  | @ins a s ha _ ih =>
    convert ih.union (ih.image (N := Family M) (f := fun y v => insert (a y) v)
      fun _ hv => ins ha hv) using 1
    ext y u
    simp only [powerset_insert, mem_union, mem_image]
  | branch hp _ _ ih ik => simpa only [apply_ite Finset.powerset] using branch hp ih ik

theorem all {p : Y → V → Prop} (hs : Family M s)
    (hp : ∀ a, M a → MeasurableSet {y | p y (a y)}) :
    MeasurableSet {y | ∀ v ∈ s y, p y v} := by
  induction hs with
  | nil => simp
  | ins ha _ ih => simpa only [forall_mem_insert, Set.ofPred_and] using (hp _ ha).inter ih
  | @branch p _ s t hp' _ _ ih ik =>
    convert (hp'.inter ih).union (hp'.compl.inter ik) using 1
    ext y
    by_cases h : p y <;> simp [h]

theorem mem {a : Y → V} (hs : Family M s) (ha : M a)
    (he : ∀ b c, M b → M c → MeasurableSet {y | b y = c y}) :
    MeasurableSet {y | a y ∈ s y} := by
  have h := hs.all (p := fun y b => a y ≠ b) fun b hb => (he a b ha hb).compl
  simpa [Set.compl_ofPred] using h.compl

theorem equal (hs : Family M s) (ht : Family M t)
    (he : ∀ b c, M b → M c → MeasurableSet {y | b y = c y}) :
    MeasurableSet {y | s y = t y} := by
  have h := hs.all (p := fun y b => b ∈ t y) fun _ hb => ht.mem hb he
  have k := ht.all (p := fun y b => b ∈ s y) fun _ hb => hs.mem hb he
  convert h.inter k using 1
  ext y
  exact ⟨fun e => ⟨fun _ hx => e ▸ hx, fun _ hx => e ▸ hx⟩,
    fun h => Finset.Subset.antisymm (fun _ => h.1 _) (fun _ => h.2 _)⟩

theorem sum {f : Y → V → ℝ} (hs : Family M s)
    (he : ∀ b c, M b → M c → MeasurableSet {y | b y = c y})
    (hf : ∀ a, M a → Measurable (fun y => f y (a y))) :
    Measurable (fun y => ∑ v ∈ s y, f y v) := by
  induction hs with
  | nil => simp
  | @ins a s ha hs ih =>
    convert ih.ite (hs.mem ha he) ((hf _ ha).add ih) using 1 <;> try infer_instance
    funext y
    by_cases h : a y ∈ s y
    · simp [h, insert_eq_of_mem h]
    · simp [h]
  | @branch p _ s t hp _ _ ih ik =>
    convert ih.ite hp ik using 1 <;> try infer_instance
    funext y
    by_cases h : p y <;> simp [h]

theorem prod {f : Y → V → ℝ} (hs : Family M s)
    (he : ∀ b c, M b → M c → MeasurableSet {y | b y = c y})
    (hf : ∀ a, M a → Measurable (fun y => f y (a y))) :
    Measurable (fun y => ∏ v ∈ s y, f y v) := by
  induction hs with
  | nil => simp
  | @ins a s ha hs ih =>
    convert ih.ite (hs.mem ha he) ((hf _ ha).mul ih) using 1 <;> try infer_instance
    funext y
    by_cases h : a y ∈ s y
    · simp [h, insert_eq_of_mem h]
    · simp [h]
  | @branch p _ s t hp _ _ ih ik =>
    convert ih.ite hp ik using 1 <;> try infer_instance
    funext y
    by_cases h : p y <;> simp [h]

theorem fixedImage (I : Finset W) (a : W → Y → V) (ha : ∀ i, M (a i)) :
    Family M (fun y => I.image (fun i => a i y)) := by
  induction I using Finset.induction_on with
  | empty => simpa using (nil (M := M))
  | @insert i _ _ ih => simpa only [image_insert] using ins (ha i) ih

end Family
end Weiss.Local
