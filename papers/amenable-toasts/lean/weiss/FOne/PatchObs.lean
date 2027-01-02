import FOne.Global

/-! # Finite observations used in a parallel cell update

A choice made from the *value* of a finite observation is again a finite
observation. This requires no measurable structure on the type of records
or on the type of solutions.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace FOne.Patch

section Operations
variable {W X Y Z T : Type*} [MeasurableSpace W] [MeasurableSpace X]

theorem obs_const (y : Y) : FinObs (fun _ : X => y) := by
  refine ⟨(Set.finite_singleton y).subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Set.mem_singleton y
  · intro y'
    by_cases h : y = y' <;> simp [h]

theorem obs_pre {f : X → Y} (hf : FinObs f) {g : W → X} (hg : Measurable g) :
    FinObs (fun w => f (g w)) :=
  ⟨hf.1.subset (Set.range_comp_subset_range g f), fun y => (hf.2 y).preimage hg⟩

theorem obs_map (g : Y → Z) {f : X → Y} (hf : FinObs f) :
    FinObs (fun x => g (f x)) := by
  refine ⟨?_, ?_⟩
  · exact (hf.1.image g).subset (fun _ ⟨x, hx⟩ => ⟨f x, ⟨x, rfl⟩, hx⟩)
  · intro z
    let B := {y | y ∈ Set.range f ∧ g y = z}
    have hB : B.Countable := hf.1.countable.mono (fun _ h => h.1)
    have he : {x | g (f x) = z} = ⋃ y ∈ B, {x | f x = y} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · exact fun h => ⟨f x, ⟨⟨x, rfl⟩, h⟩, rfl⟩
      · rintro ⟨_, hy, rfl⟩
        exact hy.2
    rw [he]
    exact MeasurableSet.biUnion hB fun y _ => hf.2 y

theorem obs_pair {f : X → Y} {g : X → Z} (hf : FinObs f) (hg : FinObs g) :
    FinObs (fun x => (f x, g x)) := by
  refine ⟨(hf.1.prod hg.1).subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
  · rintro ⟨y, z⟩
    simp only [Prod.mk.injEq]
    exact (hf.2 y).inter (hg.2 z)

theorem obs_bin (k : Y → Z → T) {f : X → Y} {g : X → Z} (hf : FinObs f) (hg : FinObs g) :
    FinObs (fun x => k (f x) (g x)) :=
  obs_map (fun p => k p.1 p.2) (obs_pair hf hg)

theorem obs_app {f : X → Y → Z} {g : X → Y} (hf : FinObs f) (hg : FinObs g) :
    FinObs (fun x => f x (g x)) :=
  obs_bin (fun k y => k y) hf hg

theorem obs_pi {I : Type*} [Finite I] {f : X → I → Y}
    (h : ∀ i, FinObs (fun x => f x i)) : FinObs f := by
  constructor
  · have he := Set.Finite.pi' (t := fun i => Set.range (fun x => f x i)) (fun i => (h i).1)
    refine he.subset ?_
    rintro _ ⟨x, rfl⟩ i
    exact ⟨x, rfl⟩
  · intro y
    have he : {x | f x = y} = ⋂ i, {x | f x i = y i} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => (h i).2 _

theorem obs_prop {p : X → Prop} (hp : MeasurableSet {x | p x}) : FinObs p := by
  refine ⟨Set.finite_univ.subset (Set.subset_univ _), ?_⟩
  intro q
  by_cases h : q
  · simpa only [eq_iff_iff, iff_true_intro h, iff_true] using hp
  · simpa only [eq_iff_iff, iff_false_intro h, iff_false, Set.compl_ofPred] using hp.compl

theorem obs_ite {p : X → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    {f g : X → Y} (hf : FinObs f) (hg : FinObs g) :
    FinObs (fun x => if p x then f x else g x) := by
  have h := obs_bin (fun q : Prop => fun z : Y × Y => if q then z.1 else z.2)
    (obs_prop hp) (obs_pair hf hg)
  convert h using 1
  funext x
  by_cases hx : p x <;> simp [hx]

theorem obs_tests {m : ℕ} {A : X → Tests m} (h : ∀ i b, MeasurableSet {x | A x i b}) :
    FinObs A :=
  obs_pi fun i => obs_pi fun b => obs_prop (h i b)

/-- Choose once per observed predicate. Two points with the same predicate
therefore obtain the same witness, even when the witnesses are not unique. -/
theorem obs_choose {q : X → Y → Prop} (hq : FinObs q) (h : ∀ x, ∃ y, q x y) :
    ∃ g : X → Y, FinObs g ∧ ∀ x, q x (g x) := by
  let code (x : X) : Set.range q := ⟨q x, ⟨x, rfl⟩⟩
  have hc : FinObs code := by
    have := hq.1.fintype
    refine ⟨Set.finite_univ.subset (Set.subset_univ _), ?_⟩
    intro v
    simp only [code, Subtype.ext_iff]
    exact hq.2 v.val
  have hw (v : Set.range q) : ∃ y, v.val y := by
    rcases v with ⟨_, x, rfl⟩
    exact h x
  exact ⟨_, obs_map (fun v => (hw v).choose) hc, fun x => (hw (code x)).choose_spec⟩

end Operations

section Graph
variable {G X : Type*} [Group G] [MulAction G X] {S : Finset G} {x y : X} {m : ℕ}

theorem mem_hood : y ∈ hood S x ↔ Adj S x y := mem_image

theorem adj_self (hs : SymmMoves S) (x : X) : Adj S x x :=
  ⟨1, hs.1, one_smul _ _⟩

theorem adj_rev (hs : SymmMoves S) (h : Adj S x y) : Adj S y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, hs.2 g hg, inv_smul_smul g x⟩

/-- Only the edge restrictions of a field have to be observable. -/
def cut (S : Finset G) (a : X → X → Vec m) (x y : X) : Vec m :=
  if Adj S x y then a x y else 0

theorem cut_of_adj (a : X → X → Vec m) (h : Adj S x y) : cut S a x y = a x y :=
  if_pos h

theorem cut_skew (hs : SymmMoves S) {a : X → X → Vec m} (ha : Skew a) :
    Skew (cut S a) := by
  intro x y i
  by_cases h : Adj S x y
  · rw [cut_of_adj a h, cut_of_adj a (adj_rev hs h)]
    exact ha _ _ _
  · have h' : ¬ Adj S y x := fun hxy => h (adj_rev hs hxy)
    simp [cut, h, h']

variable [MeasurableSpace X] [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x))

include hm

theorem measurable_adj (S : Finset G) {p q : X → X} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {w | Adj S (p w) (q w)} := by
  have he : {w | Adj S (p w) (q w)} = ⋃ g ∈ S, {w | g • p w = q w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Adj]
  rw [he]
  exact S.measurableSet_biUnion fun g _ => measurableSet_eq_fun ((hm g).comp hp) hq

theorem measurable_border (S : Finset G) {z : X → X} (hz : Measurable z) :
    MeasurableSet {x | border S z x} := by
  have he : {x | border S z x} = ⋃ g ∈ S, {x | z x ≠ z (g • x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hneq⟩
      exact ⟨g, hg, hneq⟩
    · rintro ⟨g, hg, hneq⟩
      exact ⟨_, ⟨g, hg, rfl⟩, hneq⟩
  rw [he]
  exact S.measurableSet_biUnion fun g _ => (measurableSet_eq_fun hz (hz.comp (hm g))).compl

theorem obs_cut {p q : X → X} (hp : Measurable p) (hq : Measurable q)
    {a : X → X → Vec m} (ha : ∀ g ∈ S, FinObs (fun x => a x (g • x))) :
    FinObs (fun w => cut S a (p w) (q w)) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [cut, Adj] using (obs_const (X := X) (0 : Vec m))
  | @insert g T _ ih =>
    have hT := ih fun t ht => ha t (mem_insert_of_mem ht)
    have hg := obs_pre (ha g (mem_insert_self _ _)) hp
    have he : (fun w => cut (insert g T) a (p w) (q w)) =
        fun w => if g • p w = q w then a (p w) (g • p w) else cut T a (p w) (q w) := by
      funext w
      by_cases h : g • p w = q w
      · rw [if_pos h, cut_of_adj a (show Adj (insert g T) (p w) (q w) from
          ⟨g, mem_insert_self _ _, h⟩), h]
      · have heq : Adj (insert g T) (p w) (q w) ↔ Adj T (p w) (q w) := by
          simp [Adj, h]
        simp only [cut, heq, if_neg h]
    rw [he]
    exact obs_ite (measurableSet_eq_fun ((hm g).comp hp) hq) hg hT

/-- Adding a move contributes a summand only if its endpoint was absent.
In particular the sum is over points even for actions with stabilizers. -/
theorem obs_hood_sum {Y : Type*} [AddCommMonoid Y] (f : X → X → Y)
    (hf : ∀ g ∈ S, FinObs (fun x => f x (g • x))) :
    FinObs (fun x => ∑ y ∈ hood S x, f x y) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [hood] using (obs_const (X := X) (0 : Y))
  | @insert g T _ ih =>
    have hT := ih fun t ht => hf t (mem_insert_of_mem ht)
    have hg := hf g (mem_insert_self _ _)
    have he : (fun x => ∑ y ∈ hood (insert g T) x, f x y) =
        fun x => if Adj T x (g • x) then ∑ y ∈ hood T x, f x y
          else f x (g • x) + ∑ y ∈ hood T x, f x y := by
      funext x
      have hh : hood (insert g T) x = insert (g • x) (hood T x) := image_insert _ _ _
      rw [hh, ← mem_hood]
      split
      · rename_i h
        rw [insert_eq_of_mem h]
      · rename_i h
        rw [sum_insert h]
    rw [he]
    exact obs_ite (measurable_adj hm T measurable_id (hm g)) hT (obs_bin (· + ·) hg hT)

end Graph

end FOne.Patch
