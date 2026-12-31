import FiniteSeries.Packing
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # §§3–4. Word balls of increasing finite symmetric generating sets -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open scoped Pointwise

structure Alphabet (G : Type) [Group G] where
  T : Finset G
  one : 1 ∈ T
  inv : ∀ g ∈ T, g⁻¹ ∈ T

def Alphabet.words (S : Alphabet G) : Balls G where
  B n := S.T ^ n
  one _ := Finset.one_mem_pow S.one
  mono _ _ l := Finset.pow_subset_pow_right S.one l
  inv := by
    intro n g hg
    induction n generalizing g with
    | zero => simp only [pow_zero,Finset.mem_one] at *;simp [hg]
    | succ n ih =>
      rw [pow_succ] at hg
      rw [pow_succ']
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
      exact Finset.mem_mul.mpr ⟨_,S.inv _ hy,_,ih hx,(mul_inv_rev x y).symm⟩
  mul := by
    intro m n g h a b
    rw [pow_add]
    exact Finset.mem_mul.mpr ⟨_,a,_,b,rfl⟩

def Alphabet.symmetrize (T : Finset G) : Alphabet G where
  T := insert 1 (T ∪ T⁻¹)
  one := Finset.mem_insert_self ..
  inv := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|h
    · simp
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp h with a|b
    · exact Finset.mem_union_right _ (Finset.mem_inv.mpr ⟨_,a,rfl⟩)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp b
      rw [inv_inv]
      exact Finset.mem_union_left _ hx

/-- The action metrics at consecutive stages decrease. -/
theorem Alphabet.exhaust [Countable G] :
    ∃ A : ℕ → Alphabet G, Monotone (fun n => (A n).T) ∧ ∀ g, ∃ n, g ∈ (A n).T := by
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let T n := (Finset.range n).image e
  have m : Monotone T := fun _ _ l => Finset.image_subset_image (Finset.range_mono l)
  refine ⟨fun n => symmetrize (T n),?_,?_⟩
  · exact fun i j h => Finset.insert_subset_insert _
      (Finset.union_subset_union (m h) (Finset.inv_subset_inv (m h)))
  · intro g
    obtain ⟨n,rfl⟩ := he g
    exact ⟨n+1,Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self n))))⟩

variable {Q : Type} [Group Q]

/-- Local finiteness of the kernel, stated with the ordinary subgroup closure. -/
def LocallyFinite (π : G →* Q) :=
  ∀ S : Set G, S.Finite → S ⊆ π.ker → (↑(Subgroup.closure S) : Set G).Finite

/-- Theorem 2 after Lemma 3 and §3.1. No uniform bound over the stages
of the finitely generated exhaustion is needed. -/
theorem theorem2_of_uniform [Countable G] [MeasurableEq X] [MeasurableConstSMul G X]
    (π : G →* Q) (loc : LocallyFinite π)
    (u : ∀ S : Alphabet G, S.words.Uniform π X)
    (poly : ∀ S : Alphabet G, ∃ b : ℕ, S.words.Polynomial π b) :
    Hyperfinite G X ∧ ∀ (S : Alphabet G) (b : ℕ), S.words.Polynomial π b →
      S.words.Overlap X (5^(b+1)) := by
  have loc' (D : Balls G) : D.Local π := fun s hs sub _ => loc s hs sub
  refine ⟨?_,fun S _ p => Balls.partition_of_uniform (loc' _) (u S) p⟩
  obtain ⟨A,m,ex⟩ := Alphabet.exhaust (G := G)
  let W : Sequence G := {
    D := fun n => (A n).words
    inc := fun h _ => Finset.pow_subset_pow_left (m h)
    full := by
      intro g
      obtain ⟨n,h⟩ := ex g
      exact ⟨n,1,by simpa only [Alphabet.words,pow_one] using h⟩ }
  choose b hb using fun n => poly (A n)
  exact hyperfinite_of_uniform W π b (fun _ => loc' _) (fun _ => u _) hb

end FiniteSeries
