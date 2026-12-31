import Paper8.ExampleSamples
import Paper8.LabelsExpansion
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Prod

/-! §3.1. Left Følner sets give the clopen comparison input for arbitrary
actions. Complete each partial translation on the good part of the
finite set to a permutation of the samples. -/

open Finset Paper8
open scoped Classical Pointwise
namespace Paper9
abbrev Amenable (G : Type) [Group G] := LeftFolner G

namespace Amenable
variable {G : Type} [Group G]

lemma samples (g : G) (F : Finset G) :
    ∃ e : Equiv.Perm F, ∀ x : F, g*x.val ∈ F → (e x).val = g*x.val := by
  let P := {x : F // g*x.val ∈ F}
  let f (x : P) := x.val
  let h (x : P) : F := ⟨_,x.property⟩
  have inj : Function.Injective h := fun x y t =>
    Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val t)))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f h Subtype.val_injective inj
  exact ⟨e,fun x hx => congrArg Subtype.val (he ⟨x,hx⟩)⟩

lemma defect (T F : Finset G) (one : 1 ∈ T) (g : G) (hg : g ∈ T) :
    ∃ e : Equiv.Perm F,
      (∑ x : F, Sample.err (g * x.val) (e x).val) ≤ ((T*F).card : ℝ) - F.card := by
  obtain ⟨e,he⟩ := samples g F
  refine ⟨e,?_⟩
  let D := univ.filter fun x : F => g * x.val ≠ (e x).val
  have sub : F ⊆ T*F := fun x hx => mem_mul.mpr ⟨1,one,x,hx,one_mul _⟩
  have bound : D.card ≤ ((T*F) \ F).card := by
    apply card_le_card_of_injOn (fun x => g*x.val)
    · exact fun x hx => mem_sdiff.mpr ⟨mem_mul.mpr ⟨g,hg,_,x.property,rfl⟩,
        fun h => (mem_filter.mp hx).2 (he x h).symm⟩
    exact fun _ _ _ _ h => Subtype.ext (mul_left_cancel h)
  have eq : (∑ x : F, Sample.err (g * x.val) (e x).val) = (D.card : ℝ) := by
    unfold D
    rw [← sum_boole]
    exact sum_congr rfl fun x _ => by simp [Sample.err,ite_not]
  rw [eq,← Nat.cast_sub (card_le_card sub),← card_sdiff_of_subset sub]
  exact Nat.cast_le.mpr bound

theorem action (h : Amenable G) (X : Type) [TopologicalSpace X] [MulAction G X] :
    TopologicallyAmenable G X := by
  apply Sample.Good.amenable
  intro L ε pos
  let T := insert 1 L
  obtain ⟨F,nonempty,small⟩ := h T (mem_insert_self _ _) ε pos
  let : Nonempty F := ⟨⟨_,nonempty.choose_spec⟩⟩
  refine ⟨F,inferInstance,inferInstance,fun i _ => i.val,fun _ => .const _,?_⟩
  intro g hg x
  obtain ⟨e,he⟩ := defect T F (mem_insert_self _ _) g (mem_insert_of_mem hg)
  refine ⟨e,he.trans_lt ?_⟩
  rw [Fintype.card_coe]
  linarith only [small]

theorem prod (h : Amenable G) (P : Type) [Group P] [Fintype P] :
    Amenable (G × P) := by
  let : DecidableEq (G × P) := Classical.decEq _
  intro T one ε pos
  obtain ⟨F,hF,lt⟩ := h (T.image Prod.fst) (mem_image_of_mem Prod.fst one) ε pos
  refine ⟨F ×ˢ univ,hF.product univ_nonempty,?_⟩
  have sub : T * (F ×ˢ (univ : Finset P)) ⊆ (T.image Prod.fst * F) ×ˢ univ := by
    intro x hx
    obtain ⟨g,hg,f,hf,rfl⟩ := mem_mul.mp hx
    exact mem_product.mpr ⟨mem_mul.mpr ⟨_,mem_image_of_mem _ hg,_,
      (mem_product.mp hf).1,rfl⟩,mem_univ _⟩
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) ?_
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_lt_mul_of_pos_right lt (by positivity)

end Amenable
end Paper9
