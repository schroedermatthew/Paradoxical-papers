import Paper9.DimWindow

/-! A symmetric window in a prescribed finite family of cosets. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

def around (C : Finset H) := insert 1 (C ∪ C⁻¹)

lemma around_sym (C : Finset H) : Sym (around C) := by
  intro g m
  rcases Finset.mem_insert.mp m with rfl|h
  · simp [around]
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_union.mp h with l|l
  · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨_,l,rfl⟩)
  obtain ⟨v,i,rfl⟩ := Finset.mem_inv.mp l
  exact Finset.mem_union_left _ (by simpa)

lemma enlarge [M.Normal] (C S : Finset H) (m : ∀ g ∈ S, g ∈ M) :
    ∃ A : Finset H, (∀ g ∈ A, g ∈ M) ∧ around (C*S) ⊆ around C * A := by
  let R := (C ×ˢ S).image (fun p => p.1*p.2⁻¹*p.1⁻¹)
  refine ⟨insert 1 (S ∪ R),?_,?_⟩
  · intro g h
    rcases Finset.mem_insert.mp h with rfl|l
    · exact M.one_mem
    rcases Finset.mem_union.mp l with a|a
    · exact m g a
    obtain ⟨⟨c,s⟩,i,rfl⟩ := Finset.mem_image.mp a
    exact Subgroup.Normal.conj_mem _ (M.inv_mem (m s (Finset.mem_product.mp i).2)) _
  intro g h
  rcases Finset.mem_insert.mp h with rfl|l
  · exact Finset.mem_mul.mpr ⟨1,Finset.mem_insert_self _ _,1,Finset.mem_insert_self _ _,one_mul _⟩
  rcases Finset.mem_union.mp l with a|a
  · obtain ⟨c,i,t,j,rfl⟩ := Finset.mem_mul.mp a
    exact Finset.mem_mul.mpr ⟨_,Finset.mem_insert_of_mem (Finset.mem_union_left _ i),_,
      Finset.mem_insert_of_mem (Finset.mem_union_left _ j),rfl⟩
  obtain ⟨w,u,rfl⟩ := Finset.mem_inv.mp a
  obtain ⟨c,i,t,j,rfl⟩ := Finset.mem_mul.mp u
  have r : c*t⁻¹*c⁻¹ ∈ R := Finset.mem_image.mpr ⟨(c,t),Finset.mem_product.mpr ⟨i,j⟩,rfl⟩
  exact Finset.mem_mul.mpr ⟨_,Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_inv.mpr ⟨_,i,rfl⟩)),_,Finset.mem_insert_of_mem (Finset.mem_union_right _ r),
    by simp [← mul_assoc]⟩

lemma region (b : 1 ∈ B) (D : Finset H) :
    B ⊆ B⁻¹ * around D * B ∧ Sym (B⁻¹ * around D * B) := by
  constructor
  · intro g m
    exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
      ⟨_,Finset.mem_inv.mpr ⟨_,b,rfl⟩,1,Finset.mem_insert_self _ _,rfl⟩,_,m,by simp⟩
  intro g m
  obtain ⟨a,i,c,j,rfl⟩ := Finset.mem_mul.mp m
  obtain ⟨x,l,y,r,rfl⟩ := Finset.mem_mul.mp i
  obtain ⟨d,u,rfl⟩ := Finset.mem_inv.mp l
  exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,j,rfl⟩,
    _,around_sym D _ r,rfl⟩,_,u,by simp [mul_assoc]⟩

end Paper9.Dim
