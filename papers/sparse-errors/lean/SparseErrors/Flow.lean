import SparseErrors.Values

/-! # §2. Composition of finite transition matrices on an arbitrary action -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Accounting

/-- Row-stochastic finite-range kernel sending load p to at most load q.
The incoming estimate is required on every finite set of sources. -/
structure Flow (S : Finset G) (p q : X → ℝ) where
  a : X → X → ℝ
  good : Good (Function.uncurry a)
  nn : ∀ x y, 0 ≤ a x y
  supp : ∀ x y, a x y ≠ 0 → y ∈ S.image (· • x)
  row : ∀ x, ∑ y ∈ S.image (· • x), a x y = 1
  col : ∀ y (T : Finset X), ∑ x ∈ T, p x * a x y ≤ q y

namespace Flow
variable {S T : Finset G} {p q r : X → ℝ}

def identity [MeasurableEq X] (G : Type) [Group G] [MulAction G X]
    (p : X → ℝ) (pos : ∀ x, 0 ≤ p x) : Flow (1 : Finset G) p p where
  a x y := if x = y then 1 else 0
  good := Good.branch (measurable_fst.eq measurable_snd).setOf Good.one Good.zero
  nn _ _ := by split <;> simp
  supp := by
    intro x y h
    by_cases e : x = y
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_one.mpr rfl,(one_smul G x).trans e⟩
    simp [e] at h
  row x := by
    rw [Finset.sum_ite_eq]
    simp
  col y U := by
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split; exacts [le_rfl,pos _]

variable [MeasurableEq X] [MeasurableConstSMul G X]

/-- Multiply on the left by a new transition. The support of the resulting
kernel is T*S because the group acts on the left. -/
def compose (f : Flow S p q) (g : Flow T q r) : Flow (T*S) p r where
  a x y := ∑ z ∈ S.image (· • x), f.a x z * g.a z y
  good := by
    apply Good.sites measurable_fst S (fun z t => f.a z.1 t * g.a t z.2)
    intro i
    have m : Measurable (fun z : X × X => i • z.1) := (measurable_const_smul i).comp measurable_fst
    exact (f.good.comp (measurable_fst.prodMk m)).mul (g.good.comp (m.prodMk measurable_snd))
  nn x y := Finset.sum_nonneg fun _ _ => mul_nonneg (f.nn _ _) (g.nn _ _)
  supp := by
    intro x y h
    obtain ⟨z,hz,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (g.supp _ _ (right_ne_zero_of_mul e))
    exact Finset.mem_image.mpr ⟨_,Finset.mem_mul.mpr ⟨_,ht,_,hs,rfl⟩,mul_smul _ _ _⟩
  row := by
    intro x
    rw [Finset.sum_comm,← f.row x]
    apply Finset.sum_congr rfl
    intro z hz
    rw [← Finset.mul_sum]
    have sub : T.image (· • z) ⊆ (T*S).image (· • x) := by
      intro y hy
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨_,Finset.mem_mul.mpr ⟨_,ht,_,hs,rfl⟩,mul_smul _ _ _⟩
    rw [← Finset.sum_subset sub (fun y _ h => not_not.mp fun e => h (g.supp _ _ e)),
      g.row,mul_one]
  col := by
    intro y U
    let W := U.biUnion fun x => S.image (· • x)
    refine le_trans ?_ (g.col y W)
    have eq (x) (hx : x ∈ U) :
        p x * (∑ z ∈ S.image (· • x), f.a x z * g.a z y) =
        ∑ z ∈ W, p x * f.a x z * g.a z y := by
      rw [Finset.mul_sum]
      simp only [mul_assoc]
      apply Finset.sum_subset (fun z hz => Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)
      intro z _ hn
      have : f.a x z = 0 := not_not.mp fun e => hn (f.supp _ _ e)
      rw [this,zero_mul,mul_zero]
    rw [Finset.sum_congr rfl eq,Finset.sum_comm]
    exact Finset.sum_le_sum fun z _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (f.col z U) (g.nn _ _)

end Flow
end Accounting
end SparseErrors
