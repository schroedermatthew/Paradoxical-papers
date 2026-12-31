import Paper9.DimSaturate

/-! A bounded palette. Two conflicts in the same packing cell
already have the same color. Thus one color is always available. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

variable [N.Normal]

lemma Packed.restrict (d : Packed N B D k) (s : Over N D E) : Packed N B E k := by
  obtain ⟨col,c⟩ := d
  let r (g : H) := if e : g ∈ E then (s g e).choose else 1
  have h (g) (m : g ∈ E) : r g ∈ D ∧ (g : H ⧸ N) = r g := by
    simp only [r,dite_eq_left m]
    exact (s g m).choose_spec
  refine ⟨col ∘ r,fun u hu v hv eq => ?_⟩
  obtain ⟨b,m,e⟩ := c _ (h _ hu).1 _ (h _ hv).1 eq
  exact ⟨b,m,by rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,(h _ hu).2,(h _ hv).2,
    ← QuotientGroup.mk_inv,← QuotientGroup.mk_mul,e]⟩

lemma spare (d : Packed N B E k) (p : Marks N k X) (x : X)
    (g : ∀ u ∈ E, ∀ v ∈ E, p.c (u • x) ≠ none → p.c (v • x) ≠ none →
      Near N B (u*v⁻¹) → p.c (v • x) = p.c (u • x)) :
    ∃ j : Fin (k+1), ∀ u ∈ E, p.c (u • x) ≠ some j := by
  by_contra! bad
  choose f m a using bad
  obtain ⟨c,h⟩ := d
  have i : Function.Injective (c ∘ f) := by
    intro u v e
    have z := g _ (m u) _ (m v) (by rw [a]; simp) (by rw [a]; simp)
      (h _ (m u) _ (m v) e)
    rw [a,a] at z
    exact (Option.some.inj z).symm
  have z := Fintype.card_le_of_injective _ i
  simp at z

def wide (N : Subgroup H) [N.Normal] (B E : Finset H) :=
  E ∪ (E*E⁻¹).filter (Near N B)

lemma avoid [ContinuousConstSMul H X] (d : Packed N B E k)
    (p : Marks N k X) (h : p.safe B (wide N B E)) :
    ∃ f : X → Fin (k+1), IsLocallyConstant f ∧
      (∀ x u, u ∈ E → p.c (u • x) ≠ some (f x)) ∧
      ∀ x y, (∀ u ∈ E, p.c (u • x) = p.c (u • y)) → f x = f y := by
  let v (x : X) (u : ↥E) := p.c (u.val • x)
  let J (a : ↥E → Option (Fin (k+1))) := ∃ j, ∀ u, a u ≠ some j
  let r (a) := if e : J a then e.choose else 0
  have c : IsLocallyConstant v := Cut.vector _ (fun u =>
    p.lc.comp_continuous (continuous_const_smul u.val))
  refine ⟨r ∘ v,c.comp r,?_,fun x y e => congrArg r (funext fun i => e i.val i.property)⟩
  intro x a ma
  have l : J (v x) := by
    suffices q : ∃ j : Fin (k+1), ∀ u ∈ E, p.c (u • x) ≠ some j from
      ⟨q.choose,fun u => q.choose_spec _ u.property⟩
    apply spare d p
    intro u hu w hw m n near
    have y := h _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr ⟨u,hu,w⁻¹,
      Finset.mem_inv.mpr ⟨w,hw,rfl⟩,rfl⟩,near⟩)) _ n
    rw [mul_smul,inv_smul_smul] at y
    exact (y m (Or.inr near)).1
  simp only [Function.comp_apply,r,dite_eq_left l]
  exact l.choose_spec ⟨a,ma⟩

end Paper9.Dim
