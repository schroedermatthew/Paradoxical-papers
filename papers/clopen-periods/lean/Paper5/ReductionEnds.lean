import Paper5.ReductionSubgroup

/-!
# Finite cuts in a Cayley graph

A set is a cut when membership changes across only finitely many
edges. We use the equivalent formulation with arbitrary finite lists
of right steps. The complement of an infinite cut may also be infinite.
In that case every infinite cut can be split into two infinite cuts.
-/

namespace Paper5.Reduction
open Classical Finset
open scoped Pointwise
variable {G : Type} [Group G] {A B : Set G} {S : Finset G}

def Cut (A : Set G) : Prop :=
  ∀ T : Finset G, ∃ D : Finset G, ∀ x, x ∉ D → ∀ s ∈ T, x*s ∈ A ↔ x ∈ A

def OneEnd (G : Type) [Group G] : Prop :=
  ∀ A : Set G, Cut A → A.Infinite → Aᶜ.Finite

theorem Cut.compl (a : Cut A) : Cut Aᶜ := by
  intro T
  obtain ⟨D,h⟩ := a T
  exact ⟨D,fun x hx s hs => not_congr (h x hx s hs)⟩

theorem Cut.inter (a : Cut A) (b : Cut B) : Cut (A ∩ B) := by
  intro T
  obtain ⟨D,h⟩ := a T
  obtain ⟨F,k⟩ := b T
  exact ⟨D ∪ F,fun x hx s hs => and_congr
    (h x (fun h => hx (mem_union_left _ h)) s hs)
    (k x (fun h => hx (mem_union_right _ h)) s hs)⟩

def tr (x : G) (A : Set G) : Set G := {y | x⁻¹ * y ∈ A}

theorem Cut.translate (a : Cut A) (x : G) : Cut (tr x A) := by
  intro T
  obtain ⟨D,h⟩ := a T
  refine ⟨D.image (x * ·),fun y hy s hs => ?_⟩
  have hx : x⁻¹ * y ∉ D :=
    fun t => hy (mem_image.mpr ⟨_,t,mul_inv_cancel_left _ _⟩)
  change x⁻¹ * (y*s) ∈ A ↔ x⁻¹ * y ∈ A
  rw [← mul_assoc,h _ hx _ hs]

theorem deep (a : Cut A) (ha : A.Infinite) (T : Finset G) :
    ∃ x : G, ∀ t ∈ T, x*t ∈ A := by
  obtain ⟨D,h⟩ := a T
  obtain ⟨x,hx,hx'⟩ := ha.exists_notMem_finite D.finite_toSet
  exact ⟨x,fun t ht => (h x hx' t ht).mpr hx⟩

theorem large (e : Expands S) {D T : Finset G}
    (h : ∀ x, x ∉ D → ∀ s ∈ S, x*s ∈ A ↔ x ∈ A)
    (sub : (T : Set G) ⊆ A) (ht : D.card < T.card) : A.Infinite := by
  intro ha
  let F := ha.toFinset
  have mem (x) : x ∈ F ↔ x ∈ A := Set.Finite.mem_toFinset _
  have sub' : T ⊆ F := fun x hx => (mem _).mpr (sub hx)
  have hm : F * S ⊆ F ∪ D := by
    intro z hz
    obtain ⟨x,hx,s,hs,rfl⟩ := mem_mul.mp hz
    by_cases h' : x*s ∈ D
    · exact mem_union_right _ h'
    apply mem_union_left
    apply (mem _).mpr
    apply (h _ h' _ (e.symm s hs)).mp
    rw [mul_inv_cancel_right]
    exact (mem _).mp hx
  have b := (e.right F).trans ((card_le_card hm).trans (card_union_le _ _))
  have c := card_le_card sub'
  omega

theorem part (e : Expands S) {D E T : Finset G} {x : G}
    (a : ∀ y, y ∉ D → ∀ s ∈ S, y*s ∈ A ↔ y ∈ A)
    (b : ∀ y, y ∉ E → ∀ s ∈ S, y*s ∈ B ↔ y ∈ B)
    (ht : D.card + E.card < T.card) (sub : (T : Set G) ⊆ B)
    (deepx : ∀ t ∈ T, x*t ∈ A) : (A ∩ tr x B).Infinite := by
  apply large e (D := D ∪ E.image (x * ·)) (T := T.image (x * ·))
  · intro y hy s hs
    have hd : y ∉ D := fun h => hy (mem_union_left _ h)
    have he : x⁻¹ * y ∉ E := fun h =>
      hy (mem_union_right _ (mem_image.mpr ⟨_,h,mul_inv_cancel_left _ _⟩))
    apply and_congr (a y hd s hs)
    change x⁻¹ * (y*s) ∈ B ↔ x⁻¹ * y ∈ B
    rw [← mul_assoc,b _ he _ hs]
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact ⟨deepx t ht,show x⁻¹ * (x*t) ∈ B by rw [inv_mul_cancel_left]; exact sub ht⟩
  · rw [card_image_of_injective _ (mul_right_injective x)]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) ht

def Region (A : Set G) := Cut A ∧ A.Infinite

theorem split (e : Expands S) (a : Region A) (b : Region B) (hb : Bᶜ.Infinite) :
    ∃ U V : Set G, Region U ∧ Region V ∧ U ⊆ A ∧ V ⊆ A ∧ Disjoint U V := by
  obtain ⟨D,hd⟩ := a.1 S
  obtain ⟨E,he⟩ := b.1 S
  obtain ⟨P,hp,cp⟩ := b.2.exists_subset_card_eq (D.card+E.card+1)
  obtain ⟨Q,hq,cq⟩ := hb.exists_subset_card_eq (D.card+E.card+1)
  obtain ⟨x,hx⟩ := deep a.1 a.2 (P ∪ Q)
  refine ⟨A ∩ tr x B,A ∩ tr x Bᶜ,⟨a.1.inter (b.1.translate _),?_⟩,
    ⟨a.1.inter (b.1.compl.translate _),?_⟩,Set.inter_subset_left,Set.inter_subset_left,?_⟩
  · exact part e hd he (by omega : D.card + E.card < P.card) hp
      (fun t ht => hx t (mem_union_left _ ht))
  · exact part e hd (fun y hy s hs => not_congr (he y hy s hs))
      (by omega : D.card + E.card < Q.card) hq (fun t ht => hx t (mem_union_right _ ht))
  · exact Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy.2

end Paper5.Reduction
