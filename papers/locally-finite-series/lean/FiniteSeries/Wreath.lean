import FiniteSeries.Examples

/-! # §5.1. Word support for the lamp wreath product -/

noncomputable section
namespace FiniteSeries.Wreath
open Set SemidirectProduct Model Lamps Paint
open scoped Classical Pointwise

abbrev W := World cyclic
def t : W := inr (Multiplicative.ofAdd 1)
def bulb : Lamp →* W := inl.comp (light 0)

def keys : Alphabet W where
  T := insert t (insert t⁻¹ (Finset.univ.image bulb))
  one := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,map_one _⟩))
  inv := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at h ⊢
    rcases h with rfl|rfl|⟨g,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inl (inv_inv _)
    exact .inr (.inr ⟨_,map_inv _ g⟩)

def wreath := Subgroup.closure (↑keys.T : Set W)

theorem travel (n : ℕ) (x : W) (hx : x ∈ keys.T^n) :
    x.right.toAdd ∈ rangeI n ∧ x.left.1 = 1 ∧ x.left.2 ∈ box (rangeI n) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hx
    subst x
    exact ⟨by change (0:ℤ) ∈ rangeI 0;simp [rangeI],rfl,(box _).one_mem⟩
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨z,hz,y,hy,rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨h,r,s⟩ := ih z hz
    have a : y.right.toAdd ∈ rangeI 1 ∧ y.left.1 = 1 ∧ y.left.2 ∈ box (rangeI 0) := by
      simp only [keys,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hy
      rcases hy with rfl|rfl|⟨g,rfl⟩
      · exact ⟨by change (1:ℤ) ∈ rangeI 1;simp [rangeI],rfl,(box _).one_mem⟩
      · unfold t
        rw [← map_inv]
        exact ⟨by change (-1:ℤ) ∈ rangeI 1;simp [rangeI],rfl,(box _).one_mem⟩
      refine ⟨by change (0:ℤ) ∈ rangeI 1;simp [rangeI],rfl,?_⟩
      intro j hj
      simp [rangeI] at hj
      simp [bulb,light,show j ≠ 0 by omega]
    obtain ⟨k,l,m⟩ := a
    simp only [rangeI,Finset.mem_Icc] at h k
    rw [mul_right,mul_left]
    refine ⟨?_,?_,?_⟩
    · change z.right.toAdd + y.right.toAdd ∈ rangeI (n+1)
      simp only [rangeI,Finset.mem_Icc];omega
    · change z.left.1*(shift z.right.toAdd y.left).1 = 1
      rw [r,one_mul]
      funext d i
      change y.left.1 d (i-z.right.toAdd) = 1
      rw [l];rfl
    intro j hj
    simp only [rangeI,Finset.mem_Icc] at hj
    change z.left.2 j*y.left.2 (j-z.right.toAdd) = 1
    rw [s j (by simp only [rangeI,Finset.mem_Icc];omega),
      m _ (by simp only [rangeI,Finset.mem_Icc];omega),one_mul]

def inside : Alphabet wreath where
  T := keys.T.preimage wreath.subtype wreath.subtype_injective.injOn
  one := Finset.mem_preimage.mpr keys.one
  inv := fun _ h => Finset.mem_preimage.mpr (keys.inv _ (Finset.mem_preimage.mp h))

theorem inside_iff (x : wreath) : x ∈ inside.T ↔ x.val ∈ keys.T := by
  unfold inside
  simp only [Finset.mem_preimage]
  rfl

local instance : DecidableEq wreath := Classical.typeDecidableEq _

theorem words (n : ℕ) (x : wreath) (h : x ∈ inside.T^n) : x.val ∈ keys.T^n := by
  have e : inside.T.image wreath.subtype ⊆ keys.T := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact (inside_iff _).mp ha
  have m := Finset.mem_image_of_mem wreath.subtype h
  rw [Finset.image_pow] at m
  exact Finset.pow_subset_pow_left e m

theorem gen_all {P : Type} [Group P] (U : Alphabet P)
    (full : ∀ x, x ∈ Subgroup.closure (↑U.T : Set P)) : Generates U := by
  have h : ∀ g ∈ (↑U.T : Set P), U.words.inside g := by
    intro g hg
    exact ⟨1,by change g ∈ U.T^1;rw [pow_one];exact hg⟩
  exact fun x => U.words.inner_closure h _ (full x)

theorem generates : Generates inside := by
  let R := Subgroup.closure (↑inside.T : Set wreath)
  have e : R.map wreath.subtype = wreath := by
    unfold R
    rw [MonoidHom.map_closure]
    apply le_antisymm
    · exact (Subgroup.closure_le _).mpr (by rintro _ ⟨x,_,rfl⟩;exact x.property)
    apply Subgroup.closure_mono
    intro x hx
    exact ⟨⟨x,Subgroup.subset_closure hx⟩,(inside_iff _).mpr hx,rfl⟩
  apply gen_all
  intro x
  have m : x.val ∈ R.map wreath.subtype := e.ge x.property
  obtain ⟨y,hy,f⟩ := m
  have q : y = x := Subtype.ext f
  exact q ▸ hy

end FiniteSeries.Wreath
