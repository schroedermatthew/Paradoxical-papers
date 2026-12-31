import SparseErrors.Coloring
import SparseErrors.Rounds

/-! # §2. Partition into centers sharing one site of the current color -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Priority
variable [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- A single color affects at most one site of any test. -/
theorem site_coloring (R : Finset G) (one : 1 ∈ R) :
    ∃ u : X → ℕ, Measurable u ∧ (∀ x, u x < (R * R⁻¹).card) ∧
      ∀ x, ∀ a b : ↥R, u (a.val • x) = u (b.val • x) → a.val • x = b.val • x := by
  have h : 1 ∈ R * R⁻¹ :=
    Finset.mem_mul.mpr ⟨1,one,_,Finset.mem_inv.mpr ⟨1,one,rfl⟩,mul_inv_cancel _⟩
  have sym : ∀ g ∈ R * R⁻¹, g⁻¹ ∈ R * R⁻¹ := by
    intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_inv.mp hb
    exact Finset.mem_mul.mpr ⟨w,hw,_,Finset.mem_inv.mpr ⟨a,ha,rfl⟩,by simp⟩
  obtain ⟨u,m,b,d⟩ := coloring (X := X) _ h sym
  refine ⟨u,m,b,?_⟩
  intro x i j e
  have f := d (j.val • x) _ (Finset.mem_mul.mpr
    ⟨_,i.prop,_,Finset.mem_inv.mpr ⟨_,j.prop,rfl⟩,rfl⟩)
  rw [mul_smul,inv_smul_smul] at f
  exact not_not.mp fun n => f n e

/-- The blocks at one color, adding singletons outside A and for
unaffected centers. The displacement bound uses a common site. -/
def classes (R : Finset G) (one : 1 ∈ R) (A : Set X) (ma : MeasurableSet A)
    (u : X → ℕ) (mu : Measurable u)
    (uniq : ∀ x, ∀ a b : ↥R, u (a.val • x) = u (b.val • x) → a.val • x = b.val • x)
    (n : ℕ) : Approximation X (R⁻¹ * R) where
  rel x y := x = y ∨ x ∈ A ∧ y ∈ A ∧ ∃ a b : ↥R,
    a.val • x = b.val • y ∧ u (a.val • x) = n
  eqv := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro x y (e|⟨hx,hy,a,b,h,v⟩)
      · exact .inl e.symm
      exact .inr ⟨hy,hx,b,a,h.symm,by rwa [← h]⟩
    · rintro x y z (rfl|⟨hx,hy,a,b,h,v⟩) f
      · exact f
      rcases f with rfl|⟨_,hz,c,d,e,w⟩
      · exact .inr ⟨hx,hy,a,b,h,v⟩
      have same := uniq y b c (by rw [← h,v,w])
      exact .inr ⟨hx,hz,a,d,h.trans (same.trans e),v⟩
  borel := ((measurable_fst.eq measurable_snd).or
    ((ma.mem.comp measurable_fst).and ((ma.mem.comp measurable_snd).and
      (Measurable.exists fun a : ↥R => Measurable.exists fun b : ↥R =>
        let x := (measurable_const_smul a.val).comp (measurable_fst (α := X) (β := X))
        (x.eq ((measurable_const_smul b.val).comp measurable_snd)).and
          ((mu.comp x).eq measurable_const))))).setOf
  moves := by
    rintro x y (rfl|⟨_,_,a,b,e,_⟩)
    · exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨1,one,rfl⟩,1,one,rfl⟩,by simp⟩
    exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,b.prop,rfl⟩,_,a.prop,rfl⟩,
      by rw [mul_smul,e,inv_smul_smul]⟩
  one := Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨1,one,rfl⟩,1,one,inv_mul_cancel _⟩
  symm := by
    intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_inv.mp ha
    exact Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨b,hb,rfl⟩,w,hw,by simp⟩

end Priority
end SparseErrors
