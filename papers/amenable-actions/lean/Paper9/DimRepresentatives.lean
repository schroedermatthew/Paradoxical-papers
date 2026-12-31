import Paper9.DimConjugate

/-! Choose finite symmetric representatives of all quotient
points in the coordinate cube. Sort a translated product with
the element of C at the right. -/
open Set
open scoped Classical Pointwise
namespace Paper9.Dim
variable {H : Type} [Group H] {N M : Subgroup H} [N.Normal]

variable {I : Type} [Fintype I] (d : Grid N M I)
include d

lemma Grid.representatives (r : ℕ) :
    ∃ B : Finset H, 1 ∈ B ∧ (∀ b ∈ B, b ∈ M) ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
      (∀ b ∈ B, ∃ x, Cube r x ∧ d.χ x = (b : H ⧸ N)) ∧
      ∀ x, Cube r x → ∃ b ∈ B, (b : H ⧸ N) = d.χ x := by
  choose u m e using d.into
  let V := (Cube.finite (I := I) r).toFinset.image u
  let B := insert 1 (V ∪ V⁻¹)
  refine ⟨B,Finset.mem_insert_self _ _,?_,?_,?_,?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact M.one_mem
    rcases Finset.mem_union.mp h with a|a
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp a
      exact m _
    obtain ⟨g,hg,rfl⟩ := Finset.mem_inv.mp a
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg
    exact M.inv_mem (m _)
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact Finset.mem_insert.mpr (Or.inl inv_one)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp h with a|a
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv a)
    obtain ⟨g,hg,rfl⟩ := Finset.mem_inv.mp a
    rw [inv_inv]
    exact Finset.mem_union_left _ hg
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact ⟨0,Cube.zero _,d.zero.trans (map_one (QuotientGroup.mk' N)).symm⟩
    rcases Finset.mem_union.mp h with a|a
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp a
      exact ⟨x,(Cube.finite r).mem_toFinset.mp hx,(e _).symm⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_inv.mp a
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    have q : Cube r x := (Cube.finite r).mem_toFinset.mp hx
    refine ⟨-x,q.neg,?_⟩
    rw [d.neg,← e]
    exact (map_inv (QuotientGroup.mk' N) _).symm
  intro x h
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ ((Cube.finite _).mem_toFinset.mpr h))),e x⟩

lemma Grid.footprint [M.Normal] (C : Finset H) :
    ∃ k : ℕ, ∀ S : Finset H, (∀ s ∈ S, s ∈ M) →
      ∃ (r : ℕ) (B : Finset H), 0 < r ∧ 1 ∈ B ∧
        (∀ b ∈ B, b ∈ M) ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
        (∀ x, Cube r x → ∃ b ∈ B, (b : H ⧸ N) = d.χ x) ∧
        ∀ u ∈ B⁻¹ * C * S * B, ∃ c ∈ C, ∃ x, Cube (k*r) x ∧
          (u : H ⧸ N) = d.χ x * (c : H ⧸ N) := by
  obtain ⟨a,conj⟩ := d.conjugate C
  refine ⟨1+(a+a),?_⟩
  intro S hS
  obtain ⟨r,p,s⟩ := d.bound S hS
  obtain ⟨B,one,m,inv,b,h⟩ := d.representatives r
  refine ⟨r,B,p,one,m,inv,h,?_⟩
  intro u hu
  obtain ⟨_,e,y,hy,rfl⟩ := Finset.mem_mul.mp hu
  obtain ⟨_,f,z,hz,rfl⟩ := Finset.mem_mul.mp e
  obtain ⟨x,hx,c,hc,rfl⟩ := Finset.mem_mul.mp f
  obtain ⟨x',hx',rfl⟩ := Finset.mem_inv.mp hx
  obtain ⟨v,cv,ev⟩ := b _ (inv x' hx')
  obtain ⟨w,cw,ew⟩ := b _ hy
  obtain ⟨t,ct,et⟩ := s _ hz
  obtain ⟨j,cj,ej⟩ := conj _ hc _ _ (ct.add cw)
  refine ⟨c,hc,v+j,?_,?_⟩
  · rw [Nat.add_mul,one_mul,Nat.add_mul]
    rw [Nat.mul_add] at cj
    exact cv.add cj
  let π := QuotientGroup.mk' N
  change π (x'⁻¹ * c * z * y) = _
  rw [map_mul,map_mul,map_mul,d.add,ev,ej,d.add,et,ew,mul_assoc, mul_assoc, mul_assoc]
  simp only [mul_assoc,inv_mul_cancel,mul_one]
  rfl

end Paper9.Dim
