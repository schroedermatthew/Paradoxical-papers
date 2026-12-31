import Paper7.RelativeCopies

/-!
# Paper 7, §4.2. Compression relative to a Borel subset

The subset is represented by a measurable embedding e. Its image need not
be invariant under the ambient action. We retain a finite list of ambient
moves and a measurable map on the subset.
-/

open Function Set Paper7.Threshold
open Paper7.Arrays.Example (Γ T)
namespace Paper7.Auto
open Arrows Paper7.Ordering

variable {G X Y : Type} [Group G] [MulAction G Y] [MeasurableSpace X] {n : ℕ}

def Relative (G : Type) [Group G] [MulAction G Y] (e : X → Y) : Prop :=
  ∃ f : X → X, Measurable f ∧ Injective f ∧
    (∃ S : Finset G, ∀ x, Lists.Allowed S (e x) (e (f x))) ∧
    ∀ x, ∃ y, y ∉ range f ∧ ∃ g : G, g • e x = e y

/-- Relative finite Borel compression on all subsets with an adjacent
rearrangement at index n. -/
def FC (n : ℕ) : Prop :=
  ∀ (G X Y : Type) [Group G] [Countable G] [MulAction G Y]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y],
    (∀ g : G, Measurable (fun y : Y => g • y)) →
    ∀ e : X → Y, MeasurableEmbedding e → ∀ (u : Rule X n) (S : Finset G),
    (∀ a, Lists.Allowed S (e a.1) (e (u a).1)) → Relative G e

theorem relative_array [StandardBorelSpace X] (e : X → Y) (u : Rule X n)
    (S : Finset G) (hs : ∀ a, Lists.Allowed S (e a.1) (e (u a).1))
    (c : FiniteCompression (Γ n) (T n)) : Relative G e := by
  classical
  obtain ⟨col,hc,hp⟩ := coloring u
  let p : Painting u := ⟨col,hc,hp⟩
  let := Arrays.Example.countable n
  let := p.action
  let F := insert 1 (S ∪ S.image Inv.inv)
  have step (i : Palette n) (x : X) : Lists.Allowed F (e x) (e (TreeGame.generator i • x)) := by
    rw [p.one_step]
    rcases p.cases_flip i x with h|⟨a,b,_,rfl,he⟩
    · exact ⟨1,Finset.mem_insert_self _ _,by rw [one_smul,h]⟩
    obtain ⟨g,hg,eg⟩ := hs a
    rw [← he]
    cases b
    · exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hg)),eg⟩
    · refine ⟨g⁻¹,Finset.mem_insert_of_mem (Finset.mem_union.mpr
        (.inr (Finset.mem_image.mpr ⟨g,hg,rfl⟩))),?_⟩
      change g⁻¹ • e (u a).1 = e a.1
      rw [← eg,inv_smul_smul]
  have word (h : Γ n) : ∃ R : Finset G, ∀ x, Lists.Allowed R (e x) (e (h • x)) := by
    obtain ⟨l,rfl⟩ := TreeGame.as_word h
    induction l with
    | nil => exact ⟨{1},fun x => ⟨1,Finset.mem_singleton_self _,by simp⟩⟩
    | cons i l ih =>
      obtain ⟨R,hR⟩ := ih
      refine ⟨Finset.image₂ (· * ·) F R,fun x => ?_⟩
      obtain ⟨t,ht,et⟩ := hR x
      obtain ⟨v,hv,ev⟩ := step i ((l.map TreeGame.generator).prod • x)
      refine ⟨v*t,Finset.mem_image₂.mpr ⟨v,hv,t,ht,rfl⟩,?_⟩
      rw [mul_smul,et,ev,List.map_cons,List.prod_cons,mul_smul]
  choose R hR using word
  obtain ⟨w,hf,hw,hi,ho⟩ := c.pullback p.array p.measurable_array p.equivariant
  refine ⟨fun x => w x • x,measurable_switch (a := w) hw (fun g x => g • x)
    p.measurable_move,hi,⟨hf.toFinset.biUnion R,fun x => ?_⟩,fun x => ?_⟩
  · obtain ⟨g,hg,eg⟩ := hR (w x) x
    exact ⟨g,Finset.mem_biUnion.mpr ⟨_,hf.mem_toFinset.mpr (mem_range_self x),hg⟩,eg⟩
  · obtain ⟨h,hh⟩ := ho x
    obtain ⟨g,_,eg⟩ := hR h x
    exact ⟨_,hh,g,eg⟩

theorem fc_iff_array : FC n ↔ FiniteCompression (Γ n) (T n) := by
  constructor
  · intro h
    let := Arrays.Example.countable n
    let : MetricSpace (T n) := TopologicalSpace.metrizableSpaceMetric (T n)
    have hg : ∀ g : Γ n, Measurable (fun y : T n => g • y) :=
      fun g => (continuous_const_smul g).measurable
    obtain ⟨l,hf,hc,hb⟩ := (Arrays.Example.array_upper n).symm
    obtain ⟨u,S,hS⟩ := rule_of_equiv (n := n) hg
      ⟨l,hf,fun t => (hc.isClopen_fiber t).1.measurableSet,hb⟩
    obtain ⟨f,hf,hi,⟨R,hR⟩,ho⟩ := h (Γ n) (T n) (T n) hg id .id u S hS
    obtain ⟨w,hw,hm,_,he⟩ := Lists.first_move hg hf (S := R) hR
    refine ⟨w,hw,hm,?_⟩
    rw [show (fun x => w x • x) = f from funext he]
    refine ⟨hi,fun x => ?_⟩
    obtain ⟨y,hy,g,eg⟩ := ho x
    exact ⟨g,by change g • x = y at eg; rw [eg]; exact hy⟩
  · intro c G X Y _ _ _ _ _ _ _ _ e _ u S hs
    exact relative_array e u S hs c

theorem universal_iff_fc : UniversalCompression ↔ ∀ n, 2 ≤ n → FC n := by
  rw [universal_iff_arrays,ArrayTest]
  exact forall_congr' fun _ => forall_congr' fun _ => fc_iff_array.symm

theorem FC.down (h : FC (n+1)) : FC n := by
  intro G X Y _ _ _ _ _ _ _ hg e he u S hs
  obtain ⟨v,T,ht⟩ := add_unchanged e u S hs
  exact h G X Y hg e he v T ht

/-- Disjoint Borel pieces can always be recovered from the finite bound.
Extend the prescribed map by the identity off the embedded subset. -/
theorem Relative.pieces [MeasurableSpace Y] [MeasurableEq Y] {e : X → Y}
    (c : Relative G e) (he : MeasurableEmbedding e)
    (hg : ∀ g : G, Measurable (fun y : Y => g • y)) :
    ∃ (f : X → X) (w : X → G), (range w).Finite ∧
      (∀ g, MeasurableSet {x | w x = g}) ∧ (∀ x, w x • e x = e (f x)) ∧
      Injective f ∧ ∀ x, ∃ y, y ∉ range f ∧ ∃ g : G, g • e x = e y := by
  classical
  obtain ⟨f,hf,hi,⟨S,hs⟩,ho⟩ := c
  let F := Function.extend e (e ∘ f) id
  have hF : Measurable F := he.measurable_extend (he.measurable.comp hf) measurable_id
  have eq : ∀ x, F (e x) = e (f x) := he.injective.extend_apply _ _
  have moves : ∀ y, Lists.Allowed (insert 1 S) y (F y) := by
    intro y
    by_cases h : ∃ x, e x = y
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨g,mem,hg'⟩ := hs x
      exact ⟨g,Finset.mem_insert_of_mem mem,hg'.trans (eq x).symm⟩
    · exact ⟨1,Finset.mem_insert_self _ _,(one_smul G y).trans
        (Function.extend_apply' (e ∘ f) id y h).symm⟩
  obtain ⟨w,hw,hm,_,ew⟩ := Lists.first_move hg hF moves
  exact ⟨f,w ∘ e,hw.subset (range_comp_subset_range _ _),fun g => he.measurable (hm g),
    fun x => (ew (e x)).trans (eq x),hi,ho⟩

/-- At index one the extra source tag gives the omission directly. -/
theorem fc_one : FC 1 := by
  apply fc_iff_array.mpr
  let := Arrays.Example.countable 1
  exact compression_of_doubling (Arrays.Example.array_upper 1).packs

/-- §4.2. Regroup the adjacent equivalence on a possibly noninvariant
subset. Only the ambient action is amplified. -/
theorem FC.relative_two_of_three [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Countable G] (h : FC 2)
    (hg : ∀ g : G, Measurable (fun y : Y => g • y)) (e : X → Y) (he : MeasurableEmbedding e)
    (u : Rule X 3) (S : Finset G) (hs : ∀ a, Lists.Allowed S (e a.1) (e (u a).1)) :
    Relative (G × Equiv.Perm (Fin 2)) (Prod.map e (id : Fin 2 → Fin 2)) := by
  obtain ⟨v,T,ht⟩ := regroup_three e u S hs
  have hg' : ∀ g : G × Equiv.Perm (Fin 2), Measurable (fun y : Y × Fin 2 => g • y) :=
    fun g => ((hg g.1).comp measurable_fst).prodMk
      ((measurable_of_finite g.2).comp measurable_snd)
  refine h _ _ _ hg' _ ((he.measurable.prodMap measurable_id).measurableEmbedding ?_) v T ht
  intro a b h
  exact Prod.ext (he.injective (congrArg Prod.fst h)) (congrArg (Prod.snd (α := Y)) h)

/-- The packing formulation in the case of the whole ambient space. -/
theorem FC.two_of_three [MeasurableSpace Y] [StandardBorelSpace Y] [Countable G]
    (h : FC 2) (hg : ∀ g : G, Measurable (fun y : Y => g • y)) (hp : Packs G Y 4 3) :
    FiniteCompression (G × Equiv.Perm (Fin 2)) (Y × Fin 2) := by
  obtain ⟨u,S,hs⟩ := rule_of_equiv (n := 3) hg (spare_copy hg hp (by decide))
  obtain ⟨f,hf,hi,⟨T,ht⟩,ho⟩ := h.relative_two_of_three hg id .id u S hs
  have hg' : ∀ g : G × Equiv.Perm (Fin 2), Measurable (fun y : Y × Fin 2 => g • y) :=
    fun g => ((hg g.1).comp measurable_fst).prodMk
      ((measurable_of_finite g.2).comp measurable_snd)
  obtain ⟨w,hw,hm,_,he⟩ := Lists.first_move hg' hf (S := T) ht
  refine ⟨w,hw,hm,?_⟩
  rw [show (fun x => w x • x) = f from funext he]
  refine ⟨hi,fun x => ?_⟩
  obtain ⟨y,hy,g,eg⟩ := ho x
  exact ⟨g,by change g • x = y at eg; rw [eg]; exact hy⟩

/-- This illustration applies even when three copies cannot fit into two. -/
theorem FC.array_three (h : FC 2) :
    FiniteCompression (Γ 3 × Equiv.Perm (Fin 2)) (T 3 × Fin 2) ∧ ¬ Packs (Γ 3) (T 3) 3 2 := by
  let := Arrays.Example.countable 3
  let : MetricSpace (T 3) := TopologicalSpace.metrizableSpaceMetric (T 3)
  exact ⟨h.two_of_three (fun g => (continuous_const_smul g).measurable)
    (Arrays.Example.array_upper 3).packs,TreeGame.no_array_packing (k := 2) (by decide)⟩

end Paper7.Auto
