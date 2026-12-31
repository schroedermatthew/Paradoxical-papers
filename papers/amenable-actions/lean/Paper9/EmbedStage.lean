import Paper9.EmbedLayer

/-! Construct a stage from the preceding columns and the
row form of the dimension bound at the new subgroup. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D E : Subgroup G} {b l k : ℕ}

def Bag.includes (A : Finset G) (D : Subgroup G) (h : Within A D) :
    {a : Bag G D // A ⊆ a.A} := by
  refine ⟨⟨insert 1 (A ∪ A⁻¹),?_,mem_insert_self ..,?_⟩,fun _ hg =>
    mem_insert_of_mem (mem_union_left _ hg)⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl|e
    · exact D.one_mem
    exact (mem_union.mp e).elim (h _) (h.inv _)
  intro g hg
  rcases mem_insert.mp hg with rfl|e
  · rw [inv_one]; exact mem_insert_self ..
  apply mem_insert_of_mem
  rcases mem_union.mp e with e|e
  · exact mem_union_right _ (mem_inv.mpr ⟨_,e,rfl⟩)
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp e
  rw [inv_inv]
  exact mem_union_left _ hv

structure Stage (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    (D : Subgroup G) (b l : ℕ) where
  a : Bag G D
  row : Fin b → Fin (l+1) → Row G X D
  cover : ∀ j x, ∃ i, (row i j).active x
  link : ∀ i j, (row i j).links a.A
  ramp : ∀ i, ∀ j t, j < t → ∀ g ∈ a.A, ∀ x, (row i j).active x → (row i t).active (g • x)

namespace Stage
variable (s : Stage G X D b l)

def sep (j : Fin (l+1)) (x y : X) : Prop :=
  ∃ i, ¬ ((s.row i j).active x ↔ (s.row i j).active y)

def column (j : Fin (l+1)) : Finset (Row G X D) := univ.image fun i => s.row i j

theorem column_covers (j : Fin (l+1)) (x : X) : ∃ r ∈ s.column j, r.active x := by
  obtain ⟨i,hi⟩ := s.cover j x
  exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩

theorem column_link (j : Fin (l+1)) {g : G} (hg : g ∈ s.a.A) (x : X)
    (h : ¬s.sep j x (g • x)) :
    ∀ r ∈ s.column j, r.active x → r.E x (g • x) := by
  intro r hr hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  have e : (s.row i j).active x ↔ (s.row i j).active (g • x) :=
    Classical.byContradiction fun e => h ⟨i,e⟩
  exact s.link i j _ hg x hx (e.mp hx)

def evidence (u : Fin b → Finset (Row G X E)) : Prop :=
  ∀ i j x y, (∃ r ∈ u i, r.active x) → (∀ r ∈ u i, r.active x → r.E x y) →
    (s.row i j).active x → (s.row i j).active y

def extendsStage (t : Stage G X E k b) : Prop :=
  t.a.A ⊆ s.a.A ∧ ∀ g ∈ t.a.A, ∀ x i j,
    ¬ ((s.row i j).active x ↔ (s.row i j).active (g • x)) → t.sep i.succ x (g • x)

variable [ContinuousConstSMul G X]

theorem construct (dim : DimRows G X D b) (l : ℕ) (u : Fin b → Finset (Row G X E))
    (le : E ≤ D) (A : Finset G) (hA : Within A D) :
    ∃ t : Stage G X D b l, A ⊆ t.a.A ∧ t.evidence u := by
  let M := univ.biUnion fun i => (u i).biUnion Row.M
  have hM : Within (A ∪ M) D := by
    intro g hg
    rcases mem_union.mp hg with e|e
    · exact hA _ e
    obtain ⟨i,_,e⟩ := mem_biUnion.mp e
    obtain ⟨r,_,e⟩ := mem_biUnion.mp e
    exact le (r.sub _ e)
  obtain ⟨a,ha⟩ := Bag.includes _ _ hM
  have hm (i : Fin b) : ∀ t ∈ u i, t.M ⊆ a.A :=
    fun t ht g hg => ha (mem_union_right _ (mem_biUnion.mpr
      ⟨_,mem_univ i,mem_biUnion.mpr ⟨_,ht,hg⟩⟩))
  have bs := a.ball_sub (2*l+1)
  obtain ⟨r,h,co⟩ := dim _ ((bs.mul a.sub).mul bs.inv)
  refine ⟨⟨a,fun i => (r i).cells a (u i) l (h i),?_,fun i => (r i).cell_links a _ _ _,
    fun i _ _ hj _ hg _ => (r i).ramp a _ (hm i) l (h i) hj hg⟩,
    fun _ hg => ha (mem_union_left _ hg),?_⟩
  swap
  · intro i j x y co' e hx
    apply ((r i).cell_zone a _ (hm i) l (h i) j _).mpr
    exact expand_mono _ co' e hx.1
  intro j x
  obtain ⟨i,hi⟩ := co x
  refine ⟨i,((r i).cell_zone a _ (hm i) l (h i) j _).mpr (Or.inl ⟨1,a.one_ball _,?_⟩)⟩
  rwa [one_smul]

theorem next (dim : DimRows G X D b) (l : ℕ) (t : Stage G X E k b) (le : E ≤ D)
    (I : Finset G) (hi : Within I D) :
    ∃ s : Stage G X D b l, I ⊆ s.a.A ∧ s.extendsStage t := by
  have a : Within (I ∪ t.a.A) D :=
    fun g h => (mem_union.mp h).elim (hi _) (fun e => le (t.a.sub _ e))
  obtain ⟨s,ha,r⟩ := construct dim l (fun i => t.column i.succ) le _ a
  refine ⟨s,fun _ e => ha (mem_union_left _ e),fun _ e => ha (mem_union_right _ e),?_⟩
  intro g hg x i j e
  by_contra h
  apply e
  refine ⟨r i j x _ (t.column_covers _ _) (t.column_link _ hg _ h),?_⟩
  intro hx
  apply r i j _ _ (t.column_covers _ _) _ hx
  intro f hf hy
  obtain ⟨i',_,rfl⟩ := mem_image.mp hf
  have ex : (t.row i' i.succ).active x ↔ (t.row i' i.succ).active (g • x) :=
    Classical.byContradiction fun he => h ⟨i',he⟩
  exact (t.row _ _).sym (t.link i' i.succ g hg x (ex.mpr hy) hy)

end Stage
end Paper9.Embed
