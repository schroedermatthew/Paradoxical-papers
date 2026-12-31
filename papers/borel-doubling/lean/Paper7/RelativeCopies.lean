import Paper7.AutoArrays
import Paper7.TypeDisplay

/-! # Paper 7, §4.2. Adding unchanged copies and regrouping tags

Only the ambient space carries the action. The point map need not have
invariant range. A change of inner tag extends to a permutation.
-/

noncomputable section
open Function Set Classical Paper7.Arrows
namespace Paper7.Auto

variable {G X Y : Type} [Group G] [MulAction G Y] [MeasurableSpace X] {n : ℕ}

private def splitLast (X : Type) [MeasurableSpace X] (n : ℕ) :
    E X (n+1) ≃ᵐ E X n ⊕ E X 1 :=
  letI : BorelSpace (Fin n ⊕ Fin 1) := Sparse.borel_sum
  let tags : (Fin n ⊕ Fin 1) ≃ᵐ Fin (n+1) :=
    ⟨finSumFinEquiv,measurable_of_finite _,measurable_of_finite _⟩
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) tags.symm).trans
    (MeasurableEquiv.prodSumDistrib X (Fin n) (Fin 1))

theorem add_unchanged (e : X → Y) (u : Rule X n) (S : Finset G)
    (hs : ∀ a, Lists.Allowed S (e a.1) (e (u a).1)) :
    ∃ (v : Rule X (n+1)) (T : Finset G), ∀ a, Lists.Allowed T (e a.1) (e (v a).1) := by
  let v := (splitLast X n).trans ((u.sumCongr (MeasurableEquiv.refl (E X 1))).trans
    (splitLast X (n+1)).symm)
  refine ⟨v,insert 1 S,fun a => ?_⟩
  obtain ⟨b,rfl⟩ := (splitLast X n).symm.surjective a
  unfold v
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.apply_symm_apply]
  cases b with
  | inl x =>
    obtain ⟨g,hg,eg⟩ := hs x
    exact ⟨g,Finset.mem_insert_of_mem hg,eg⟩
  | inr x => exact ⟨1,Finset.mem_insert_self _ _,one_smul G (e x.1)⟩

private def pairs (X : Type) [MeasurableSpace X] (n : ℕ) :
    E (X × Fin 2) n ≃ᵐ E X (2*n) :=
  let tags : Fin 2 × Fin n ≃ᵐ Fin (2*n) :=
    ⟨finProdFinEquiv,measurable_of_finite _,measurable_of_finite _⟩
  MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) tags)

theorem regroup_three (e : X → Y) (u : Rule X 3) (S : Finset G)
    (hs : ∀ a, Lists.Allowed S (e a.1) (e (u a).1)) :
    ∃ (v : Rule (X × Fin 2) 2) (T : Finset (G × Equiv.Perm (Fin 2))),
      ∀ a, Lists.Allowed T (Prod.map e id a.1) (Prod.map e id (v a).1) := by
  obtain ⟨r,R,hr⟩ := add_unchanged e u S hs
  obtain ⟨s,U,hu⟩ := add_unchanged e r R hr
  let v := (pairs X 2).trans ((r.trans s).trans (pairs X 3).symm)
  refine ⟨v,(Finset.image₂ (· * ·) U R) ×ˢ Finset.univ,fun a => ?_⟩
  obtain ⟨g,hg,eg⟩ := hr (pairs X 2 a)
  obtain ⟨h,hh,eh⟩ := hu (r (pairs X 2 a))
  refine ⟨(h*g,Equiv.swap a.1.2 (v a).1.2),Finset.mem_product.mpr
    ⟨Finset.mem_image₂.mpr ⟨h,hh,g,hg,rfl⟩,Finset.mem_univ _⟩,
    Prod.ext ?_ (Equiv.swap_apply_left _ _)⟩
  change (h*g) • e (pairs X 2 a).1 = e (s (r (pairs X 2 a))).1
  rw [mul_smul,eg,eh]

end Paper7.Auto
