import Paper9.DimWindow

/-! Cover a family of l sets with d marking systems. Each successive
scale is chosen before the sets are presented. The required local
independence of those sets is tested in the same quotient window
at every scale. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

variable [N.Normal] [ContinuousConstSMul H X]

def EmptyMarks (N : Subgroup H) (X : Type) [TopologicalSpace X] (k : ℕ) : Marks N k X :=
  ⟨fun _ => none,fun _ => 1,.const _,.const _,finite_range_const,fun _ => N.one_mem⟩

def Small (N : Subgroup H) (X : Type) [TopologicalSpace X] [MulAction H X] (d : ℕ) :=
  ∀ L : Finset H, (∀ g ∈ L, g ∈ N) → ∃ v : Fin d → Tile N X,
    (∀ i, (v i).ok L) ∧ ∀ x, ∃ i, x ∈ (v i).U

omit [N.Normal] [ContinuousConstSMul H X] in
lemma slice {V : Set X} (c : IsClopen V) (q : Clip D N V) (p : Tile N X)
    (h : p.ok (D.filter (· ∈ N))) :
    ∃ u : Tile N X, u.a = p.a ∧ u.U = V ∩ p.U ∧ u.ok D := by
  refine ⟨⟨_,c.inter p.cl,p.a,p.lc,p.fin,p.mem⟩,rfl,rfl,?_⟩
  intro g hg x a b
  exact h _ (Finset.mem_filter.mpr ⟨hg,q _ hg x a.1 b.1⟩) x a.2 b.2

lemma merge {R : Finset H} (r : ∀ g ∈ R, g ∈ N)
    (d : Packed N B E k) (b : 1 ∈ B) (s : B ⊆ E) (sb : Sym B) (e : Sym E)
    (v : Tile N X) (a : Patch v E) (u : ∀ x, v.a x ∈ R)
    (p : Marks N k X) (h : p.safe B (scale N B E R)) :
    ∃ q : Marks N k X, q.safe B E ∧ (∀ x, p.covers B x → q.covers B x) ∧
      ∀ x ∈ v.U, q.covers B x := by
  obtain ⟨τ,lc,fin,t⟩ := corrections v a u
  obtain ⟨w,i,j,o⟩ := saturate (Finset.mem_union_left _ (s b)) b
    (in_changes r) lc fin p h
  obtain ⟨q,l,m,c⟩ := insert_layer b s e sb d v a t w i j
  exact ⟨q,l,fun _ ⟨g,hg,n⟩ => ⟨g,hg,m _ (o _ n)⟩,c⟩

theorem stages {d : ℕ} (sm : Small N X d) (b : 1 ∈ B) (sb : Sym B)
    (pack : Packed N B D k) (n : ℕ) (z : B ⊆ E) (sym : Sym E) (over : Over N D E) :
    ∃ L : Finset H, Over N (D⁻¹*D) L ∧
      ∀ W : Fin n → Set X, (∀ i, IsClopen (W i)) → (∀ i, Clip L N (W i)) →
      ∃ p : Fin d → Marks N k X, (∀ i, (p i).safe B E) ∧
        ∀ i x, x ∈ W i → ∃ j, (p j).covers B x := by
  induction n generalizing E with
  | zero =>
    refine ⟨∅,by simp [Over],fun W _ _ => ⟨fun _ => EmptyMarks N X k,?_,?_⟩⟩
    · simp [Marks.safe,EmptyMarks]
    exact fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨v,l,c⟩ := sm ((E⁻¹*E).filter (· ∈ N)) (fun _ m => (Finset.mem_filter.mp m).2)
    let A := ⋃ i, range (v i).a
    have f : A.Finite := finite_iUnion fun _ => (v _).fin
    let R := f.toFinset
    have r : ∀ g ∈ R, g ∈ N := by
      intro g m
      obtain ⟨i,x,rfl⟩ := mem_iUnion.mp (f.mem_toFinset.mp m)
      exact (v i).mem x
    obtain ⟨u,i,j⟩ := next_scale r sym sb z over
    obtain ⟨L,m,s⟩ := ih u i j
    refine ⟨E⁻¹*E ∪ L,?_,?_⟩
    · intro g hg
      exact (Finset.mem_union.mp hg).elim (over_test over g) (m g)
    intro W cw kW
    obtain ⟨p,hp,cp⟩ := s (fun a => W a.succ) (fun _ => cw _)
      (fun _ g hg => kW _ g (Finset.mem_union_right _ hg))
    have head : Clip (E⁻¹*E) N (W 0) := fun g hg => kW _ g (Finset.mem_union_left _ hg)
    choose w aw uw ow using fun a => slice (cw 0) head (v a) (l a)
    have bound (a : Fin d) (x : X) : (w a).a x ∈ R := by
      rw [aw]
      exact f.mem_toFinset.mpr (mem_iUnion.mpr ⟨a,mem_range_self _⟩)
    choose q hq old new using fun a => merge r (pack.restrict over) b z sb sym
      (w a) (ow a) (bound a) (p a) (hp a)
    refine ⟨q,hq,?_⟩
    intro a
    cases a using Fin.cases with
    | zero =>
      intro x hx
      obtain ⟨y,hy⟩ := c x
      exact ⟨y,new y x (by rw [uw]; exact ⟨hx,hy⟩)⟩
    | succ a =>
      intro x hx
      obtain ⟨y,hy⟩ := cp a x hx
      exact ⟨y,old _ _ hy⟩

end Paper9.Dim
