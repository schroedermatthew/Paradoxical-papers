import Paper9.DimCorrection

/-! Saturating previously chosen marks over a finite family of
corrections. The enlarged conflict set is needed only in the
kernel directions. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

def grow (P E : Finset H) := P * E * P⁻¹

variable [N.Normal]

omit [MulAction H X] in
lemma grow_over {P : Finset H} (s : ∀ g ∈ P, g ∈ N) (h : Over N D E) :
    Over N D (grow P E) := by
  intro g m
  obtain ⟨a,i,b,j,rfl⟩ := Finset.mem_mul.mp m
  obtain ⟨c,l,t,r,rfl⟩ := Finset.mem_mul.mp i
  obtain ⟨d,u,rfl⟩ := Finset.mem_inv.mp j
  obtain ⟨k,v,e⟩ := h _ r
  exact ⟨k,v,by simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,
    (QuotientGroup.eq_one_iff _).mpr (s c l),(QuotientGroup.eq_one_iff _).mpr (s d u),
    inv_one,one_mul,mul_one,e]⟩

lemma Marks.relocate (p : Marks N k X) {P : Finset H} (s : ∀ g ∈ P, g ∈ N)
    (h : p.safe B (grow P E)) {x : X} {g r t : H} (m : g ∈ E)
    (i : r ∈ P) (j : t ∈ P)
    (u : p.c (r • x) ≠ none) (v : p.c (t • (g • x)) ≠ none)
    (w : p.c (r • x) = p.c (t • (g • x)) ∨ Near N B g) :
    p.c (r • x) = p.c (t • (g • x)) ∧
      p.a (t • (g • x)) * t * g = p.a (r • x) * r := by
  have d : t*g*r⁻¹ ∈ grow P E := Finset.mem_mul.mpr
    ⟨_,Finset.mem_mul.mpr ⟨_,j,_,m,rfl⟩,_,Finset.mem_inv.mpr ⟨_,i,rfl⟩,rfl⟩
  have z : (t*g*r⁻¹) • (r • x) = t • (g • x) := by simp [mul_smul]
  have f := h _ d _ u
  rw [z] at f
  have q : ((t*g*r⁻¹ : H) : H ⧸ N) = g := by
    simp [QuotientGroup.mk_mul,QuotientGroup.mk_inv,(QuotientGroup.eq_one_iff _).mpr (s t j),
      (QuotientGroup.eq_one_iff _).mpr (s r i)]
  obtain ⟨l,e⟩ := f v (w.imp_right (fun ⟨b,y,k⟩ => ⟨b,y,q.trans k⟩))
  exact ⟨l,by rw [← e]; group⟩

def Saturated (p : Marks N k X) (τ : X → H) :=
  ∀ x g, τ (g • x)*g = τ x → p.c (g • x) = p.c x

variable [ContinuousConstSMul H X]
theorem saturate (one : 1 ∈ E) (b : 1 ∈ B)
    {R : Finset H} (m : ∀ g ∈ R, g ∈ N)
    {τ : X → H} (lc : IsLocallyConstant τ) (fin : ∀ x, τ x ∈ R)
    (p : Marks N k X) (h : p.safe B (grow (R⁻¹*R) E)) :
    ∃ q : Marks N k X, q.safe B E ∧ Saturated q τ ∧ ∀ x, p.c x ≠ none → q.c x ≠ none := by
  let P := R⁻¹ * R
  have pm : ∀ g ∈ P, g ∈ N := by
    intro g hg
    obtain ⟨a,u,c,v,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨w,r,rfl⟩ := Finset.mem_inv.mp u
    exact N.mul_mem (N.inv_mem (m _ r)) (m _ v)
  have sub (x y g) (e : τ y*g = τ x) : g ∈ P :=
    Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,fin y,rfl⟩,_,fin x,by rw [← e,inv_mul_cancel_left]⟩
  let L (x : X) (u : H) := τ (u • x)*u = τ x ∧ p.c (u • x) ≠ none
  have l (u) : IsLocallyConstant fun x => L x u :=
    ((lc.comp_continuous (continuous_const_smul u)).comp₂ lc (fun a b => a*u=b)).comp₂
      (p.lc.comp_continuous (continuous_const_smul u)) (fun e a => e ∧ a ≠ none)
  let A (x : X) := ∃ u ∈ P, L x u
  have la : IsLocallyConstant A := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [P.eventually_all.mpr (fun g _ => (l g).eventually_eq x)] with y hy
    exact propext (exists_congr fun g => and_congr_right fun m => iff_of_eq (hy g m))
  obtain ⟨f,j,s⟩ := choose_move P L l
  let u (x) := @ite H (A x) (Classical.propDecidable _) (f x) 1
  have lu : IsLocallyConstant u := la.comp₂ j (fun a g => if a then g else 1)
  have e (x) : τ (u x • x) * u x = τ x := by
    unfold u
    split
    · next t => exact (s _ t).2.1
    simp
  have z (x) := sub x _ _ (e x)
  have w (x) (t : A x) : p.c (u x • x) ≠ none := by
    rw [show u x = f x from ite_eq_left t]
    exact (s _ t).2.2
  let q : Marks N k X := ⟨fun x => p.c (u x • x),fun x => p.a (u x • x)*u x,
    p.lc.comp_continuous (Cut.move lu),(p.la.comp_continuous (Cut.move lu)).comp₂ lu (· * ·),
    (p.fin.image2 (· * ·) P.finite_toSet).subset (by
      rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self _,_,z x,rfl⟩),
    fun x => N.mul_mem (p.mem _) (pm _ (z x))⟩
  have maps (x g) (d : τ (g • x)*g = τ x) (l : p.c (g • x) ≠ none) :
      q.c x = p.c (g • x) := by
    have j := sub _ _ _ d
    have y := w x ⟨g,j,d,l⟩
    have r := p.relocate pm h one (z x) j y
    rw [one_smul] at r
    exact (r l (Or.inr ⟨1,b,rfl⟩)).1
  refine ⟨q,fun g hg x => p.relocate pm h hg (z x) (z _),?_,?_⟩
  · intro x g d
    by_cases l : q.c (g • x) ≠ none
    · have r := maps x (u (g • x)*g) (by rw [mul_smul,← mul_assoc,e,d])
      rw [mul_smul] at r
      exact (r l).symm
    by_cases t : q.c x ≠ none
    · have r := maps (g • x) (u x*g⁻¹) (by rw [mul_smul,inv_smul_smul,← mul_assoc,e,← d,
        mul_inv_cancel_right])
      rw [mul_smul,inv_smul_smul] at r
      exact r t
    exact (not_ne_iff.mp l).trans (not_ne_iff.mp t).symm
  intro x j
  have r := maps x 1 (by simp)
  rw [one_smul] at r
  exact (r j).symm ▸ j

end Paper9.Dim
