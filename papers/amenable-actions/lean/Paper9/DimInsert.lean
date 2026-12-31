import Paper9.DimPalette

/-! Insert a layer. The previous marks have already been made
constant along the translations of every bounded component in the
layer. An uncovered point takes the first unused color. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

variable [N.Normal]
omit [N.Normal] in
lemma coherent (v : Tile N X) {τ : X → H}
    (t : ∀ x ∈ v.U, ∀ g ∈ E, τ (g • x) * g = rep N g * v.a x)
    (p : Marks N k X) (h : Saturated p τ)
    {x : X} (hx : x ∈ v.U) {g : H} (hy : g • x ∈ v.U)
    (e : v.a (g • x)*g = v.a x) {u w : H} (mu : u ∈ E) (mw : w ∈ E)
    (eq : (u : H ⧸ N) = w) : p.c (u • (g • x)) = p.c (w • x) := by
  have q : rep N u = rep N w := congrArg Quotient.out eq
  have l : (u*g*w⁻¹) • (w • x) = u • (g • x) := by simp [mul_smul]
  have s := h (w • x) (u*g*w⁻¹)
  rw [l] at s
  apply s
  rw [← mul_assoc,← mul_assoc,t _ hy _ mu,q,mul_assoc _ (v.a _) g,e,
    ← t _ hx _ mw,mul_inv_cancel_right]

lemma Near.flip (s : Sym B) {g : H} (h : Near N B g) : Near N B g⁻¹ := by
  obtain ⟨b,i,e⟩ := h
  exact ⟨_,s b i,by rw [QuotientGroup.mk_inv,e,QuotientGroup.mk_inv]⟩

variable [ContinuousConstSMul H X]
lemma insert_layer (b : 1 ∈ B) (s : B ⊆ E) (symm : Sym E) (sb : Sym B)
    (d : Packed N B E k) (v : Tile N X) (a : Patch v E) {τ : X → H}
    (t : ∀ x ∈ v.U, ∀ g ∈ E, τ (g • x) * g = rep N g * v.a x)
    (p : Marks N k X) (h : p.safe B (wide N B E)) (sat : Saturated p τ) :
    ∃ q : Marks N k X, q.safe B E ∧ (∀ x, p.c x ≠ none → q.c x ≠ none) ∧
      ∀ x ∈ v.U, q.covers B x := by
  obtain ⟨f,l,good,same⟩ := avoid d p h
  let U (x : X) := x ∈ v.U ∧ ¬ p.covers B x
  have cl : IsLocallyConstant U := by
    have r := Cut.vector (fun x : X => fun g : ↥B => p.c (g.val • x))
      (fun g => p.lc.comp_continuous (continuous_const_smul g.val))
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(Cut.test v.cl).eventually_eq x,r.eventually_eq x] with y ey e
    exact propext (and_congr (iff_of_eq ey) (not_congr (exists_congr fun g =>
      and_congr_right fun m => not_congr (congrArg (· = none) (congrFun e ⟨g,m⟩) |>.to_iff))))
  let q : Marks N k X :=
    ⟨fun x => if U x then some (f x) else p.c x,fun x => if U x then v.a x else p.a x,
      by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        filter_upwards [cl.eventually_eq x,l.eventually_eq x,p.lc.eventually_eq x] with y i j k
        simp only [i,j,k],
      by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        filter_upwards [cl.eventually_eq x,v.lc.eventually_eq x,p.la.eventually_eq x] with y i j k
        simp only [i,j,k],
      (v.fin.union p.fin).subset (by
        rintro _ ⟨x,rfl⟩
        dsimp only
        split
        · exact Or.inl (mem_range_self _)
        exact Or.inr (mem_range_self _)),
      fun x => by split; exact v.mem _; exact p.mem _⟩
  have keep (x) (n : p.c x ≠ none) : q.c x ≠ none := by
    by_cases r : U x <;> simp [q,r,n]
  have mixed (x g) (m : g ∈ E) (u : U x) (n : p.c (g • x) ≠ none) :
      ¬ (some (f x) = p.c (g • x) ∨ Near N B g) := by
    rintro (eq|⟨w,mw,e⟩)
    · exact good _ _ m eq.symm
    have z := coherent v t p sat u.1 (g := 1) (by simpa using u.1)
      (by simp) m (s mw) e
    rw [one_smul] at z
    exact u.2 ⟨w,mw,z ▸ n⟩
  refine ⟨q,?_,keep,?_⟩
  · intro g m x u w e
    by_cases i : U x <;> by_cases j : U (g • x) <;> simp only [q,i,j,ite_true,ite_false] at u w e ⊢
    · have mg : g ∈ E⁻¹ * E :=
        Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,s b,rfl⟩,_,m,by simp⟩
      have r := a g mg x i.1 j.1
      exact ⟨congrArg some (same _ _ fun y hy =>
        (coherent v t p sat i.1 j.1 r hy hy rfl).symm),r⟩
    · exact (mixed x g m i w e).elim
    · have z := mixed _ _ (symm _ m) j
      rw [inv_smul_smul] at z
      exact (z u (e.imp Eq.symm (Near.flip sb))).elim
    exact h _ (Finset.mem_union_left _ m) _ u w e
  intro x hx
  by_cases c : p.covers B x
  · obtain ⟨y,m,n⟩ := c
    exact ⟨y,m,keep _ n⟩
  exact ⟨1,b,by simp [q,show U x from ⟨hx,c⟩]⟩

end Paper9.Dim
