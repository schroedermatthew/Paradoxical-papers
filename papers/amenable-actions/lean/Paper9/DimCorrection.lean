import Paper9.DimDefs

/-! A finite window of kernel corrections. Its size is independent
of later restrictions of the tile to a smaller clopen set. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

omit [MulAction H X] in
lemma choose_move (F : Finset H) (P : X → H → Prop)
    (l : ∀ g, IsLocallyConstant fun x => P x g) :
    ∃ f : X → H, IsLocallyConstant f ∧ ∀ x, (∃ g ∈ F, P x g) →
      f x ∈ F ∧ P x (f x) := by
  let v (x : X) (i : ↥F) := P x i.val
  let pick (u : ↥F → Prop) := if h : ∃ i, u i then h.choose.val else 1
  refine ⟨pick ∘ v,(Cut.vector v fun _ => l _).comp pick,?_⟩
  rintro x ⟨g,m,s⟩
  have h : ∃ i, v x i := ⟨⟨g,m⟩,s⟩
  simp only [Function.comp_apply,pick,dite_eq_left h]
  exact ⟨h.choose.property,h.choose_spec⟩

variable [N.Normal]
def rep (N : Subgroup H) (g : H) : H := (g : H ⧸ N).out

def changes (N : Subgroup H) (E R : Finset H) :=
  insert 1 ((E ×ˢ R).image fun u => rep N u.1 * u.2 * u.1⁻¹)

lemma in_changes {R : Finset H} (s : ∀ g ∈ R, g ∈ N) :
    ∀ g ∈ changes N E R, g ∈ N := by
  intro g m
  rcases Finset.mem_insert.mp m with rfl|h
  · exact N.one_mem
  obtain ⟨⟨u,v⟩,muv,rfl⟩ := Finset.mem_image.mp h
  have mv : v ∈ R := (Finset.mem_product.mp (show (u,v) ∈ E ×ˢ R from muv)).2
  have h := (QuotientGroup.eq_one_iff v).mpr (s v mv)
  apply (QuotientGroup.eq_one_iff _).mp
  simp only [rep,QuotientGroup.mk_mul,QuotientGroup.out_eq',h,mul_one,
    QuotientGroup.mk_inv,mul_inv_cancel]

omit [N.Normal] in
lemma Patch.align (p : Tile N X) (h : Patch p E) {x y : X} {u v : H}
    (hx : x ∈ p.U) (hy : y ∈ p.U) (i : u ∈ E) (j : v ∈ E)
    (e : u • x = v • y) :
    (u : H ⧸ N) = v ∧ p.a x * u⁻¹ = p.a y * v⁻¹ := by
  have m : v⁻¹*u ∈ E⁻¹*E := Finset.mem_mul.mpr
    ⟨v⁻¹,Finset.mem_inv.mpr ⟨_,j,rfl⟩,u,i,rfl⟩
  have q : (v⁻¹*u) • x = y := by rw [mul_smul,e,inv_smul_smul]
  have b : (v⁻¹*u) • x ∈ p.U := q.symm ▸ hy
  have f := h _ m x hx b
  rw [q] at f
  exact ⟨(QuotientGroup.eq.mpr (p.inside h _ m x hx b)).symm,
    by rw [← f,← mul_assoc,mul_inv_cancel_right]⟩

variable [ContinuousConstSMul H X]
omit [N.Normal] in
theorem corrections (p : Tile N X) (h : Patch p E) {R : Finset H}
    (s : ∀ x, p.a x ∈ R) :
    ∃ τ : X → H, IsLocallyConstant τ ∧ (∀ x, τ x ∈ changes N E R) ∧
      ∀ x ∈ p.U, ∀ g ∈ E, τ (g • x) * g = rep N g * p.a x := by
  let v (y : X) (g : H) := g ∈ E ∧ g⁻¹ • y ∈ p.U
  have l (g) : IsLocallyConstant (fun y => v y g) :=
    ((Cut.test p.cl).comp_continuous (continuous_const_smul g⁻¹)).comp (fun b => g ∈ E ∧ b)
  obtain ⟨f,c,m⟩ := choose_move E v l
  let τ (y : X) := if v y (f y) then
    rep N (f y) * p.a ((f y)⁻¹ • y) * (f y)⁻¹ else 1
  refine ⟨τ,?_,?_,?_⟩
  · have d := p.lc.comp_continuous (Cut.move (c.comp Inv.inv))
    have b := Cut.branch c (f := fun g y => v y g) l
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [b.eventually_eq x,d.eventually_eq x,c.eventually_eq x] with y e i j
    simp only [Function.comp_apply] at i
    unfold τ
    simp only [e,i]
    rw [j]
  · intro x
    unfold τ
    split
    · next e =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(f x,p.a ((f x)⁻¹ • x)),Finset.mem_product.mpr ⟨e.1,s _⟩,rfl⟩)
    exact Finset.mem_insert_self _ _
  intro x hx g hg
  have w := m (g • x) ⟨g,hg,hg,by simpa⟩
  obtain ⟨q,d⟩ := Patch.align p h w.2.2 hx w.1 hg (smul_inv_smul _ _)
  unfold τ rep
  rw [ite_eq_left w.2,q,mul_assoc (Quotient.out _) _ (_⁻¹),d,← mul_assoc,inv_mul_cancel_right]

end Paper9.Dim
