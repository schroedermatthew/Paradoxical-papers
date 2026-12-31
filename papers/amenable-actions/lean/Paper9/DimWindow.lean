import Paper9.DimInsert

/-! Moving up one scale. The projected set of tested displacements
does not grow. This keeps the number of colors independent of how
many layers are merged. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

lemma grow_sym {P : Finset H} (s : Sym E) : Sym (grow P E) := by
  intro g m
  obtain ⟨a,i,b,j,rfl⟩ := Finset.mem_mul.mp m
  obtain ⟨c,l,t,r,rfl⟩ := Finset.mem_mul.mp i
  obtain ⟨d,u,rfl⟩ := Finset.mem_inv.mp j
  exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,u,_,s _ r,rfl⟩,_,
    Finset.mem_inv.mpr ⟨_,l,rfl⟩,by simp [mul_assoc]⟩

lemma grow_sub {P : Finset H} (one : 1 ∈ P) : E ⊆ grow P E :=
  fun g hg => Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,one,_,hg,rfl⟩,_,
    Finset.mem_inv.mpr ⟨_,one,rfl⟩,by simp⟩

variable [N.Normal]

lemma wide_sym (s : Sym E) (b : Sym B) : Sym (wide N B E) := by
  intro g m
  rcases Finset.mem_union.mp m with h|h
  · exact Finset.mem_union_left _ (s g h)
  obtain ⟨l,r⟩ := Finset.mem_filter.mp h
  obtain ⟨a,i,c,j,rfl⟩ := Finset.mem_mul.mp l
  obtain ⟨d,u,rfl⟩ := Finset.mem_inv.mp j
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_mul.mpr ⟨_,u,_,Finset.mem_inv.mpr ⟨_,i,rfl⟩,by simp⟩,r.flip b⟩)

lemma wide_over (s : Over N D E) (b : B ⊆ E) : Over N D (wide N B E) := by
  intro g m
  rcases Finset.mem_union.mp m with h|h
  · exact s g h
  obtain ⟨t,i,e⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨u,j,a⟩ := s t (b i)
  exact ⟨u,j,e.trans a⟩

lemma over_test (h : Over N D E) : Over N (D⁻¹*D) (E⁻¹*E) := by
  intro g m
  obtain ⟨a,i,b,j,rfl⟩ := Finset.mem_mul.mp m
  obtain ⟨c,l,rfl⟩ := Finset.mem_inv.mp i
  obtain ⟨u,s,e⟩ := h c l
  obtain ⟨v,t,f⟩ := h b j
  exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,s,rfl⟩,_,t,rfl⟩,
    by simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,e,f]⟩

lemma over_sub (s : Over N D E) :
    ∃ A : Finset H, (∀ g ∈ A, g ∈ N) ∧ E ⊆ D*A := by
  let A := (D⁻¹*E).filter (· ∈ N)
  refine ⟨A,fun _ m => (Finset.mem_filter.mp m).2,fun g m => ?_⟩
  obtain ⟨d,i,e⟩ := s _ m
  have u : d⁻¹*g ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,i,rfl⟩,_,m,rfl⟩,QuotientGroup.eq.mp e.symm⟩
  exact Finset.mem_mul.mpr ⟨_,i,_,u,mul_inv_cancel_left _ _⟩

def scale (N : Subgroup H) (B E R : Finset H) [N.Normal] :=
  let P := (changes N E R)⁻¹ * changes N E R
  grow P (wide N B E)

lemma next_scale {R : Finset H} (r : ∀ g ∈ R, g ∈ N)
    (s : Sym E) (sb : Sym B) (b : B ⊆ E) (h : Over N D E) :
    B ⊆ scale N B E R ∧ Sym (scale N B E R) ∧ Over N D (scale N B E R) := by
  have u : 1 ∈ changes N E R := Finset.mem_insert_self _ _
  have v : 1 ∈ (changes N E R)⁻¹ * changes N E R :=
    Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,u,rfl⟩,_,u,by simp⟩
  refine ⟨fun _ m => grow_sub v (Finset.mem_union_left _ (b m)),grow_sym (wide_sym s sb),
    grow_over ?_ (wide_over h b)⟩
  intro g hg
  obtain ⟨a,i,c,j,rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨d,l,rfl⟩ := Finset.mem_inv.mp i
  exact N.mul_mem (N.inv_mem (in_changes r d l)) (in_changes r c j)

end Paper9.Dim
