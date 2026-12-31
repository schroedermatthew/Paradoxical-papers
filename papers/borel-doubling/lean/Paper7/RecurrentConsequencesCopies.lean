import Paper7.AutoDouble
import Paper7.Classification
import Paper7.ExceptionalDensity
import Paper7.Doubling

/-!
# Paper 7, §§1.1–2.1. Packing and minimality on any finite amplification

A packing on the product with the permutation group can be read on
ordinary tags by applying the indicated permutation. In the opposite
direction a transposition on each piece realizes its label change.
-/

noncomputable section
open Function Set Classical TopologicalSpace
open scoped Paper7.Auto
namespace Paper7

namespace Copies
open Pairing
variable {G X : Type} [Group G] [MulAction G X] {m i j : ℕ}

def flat (p : (X × Fin m) × Fin i) : X × Fin (m*i) :=
  (p.1.1,finProdFinEquiv (p.1.2,p.2))

def splitTag (p : X × Fin (m*i)) : (X × Fin m) × Fin i :=
  ((p.1,(finProdFinEquiv.symm p.2).1),(finProdFinEquiv.symm p.2).2)

theorem flat_inj : Injective (flat (X := X) (m := m) (i := i)) := by
  intro p q e
  have eq := finProdFinEquiv.injective (congrArg Prod.snd e :
    finProdFinEquiv (p.1.2,p.2) = finProdFinEquiv (q.1.2,q.2))
  have ex := congrArg Prod.fst e
  have em := congrArg Prod.fst eq
  have ei := congrArg Prod.snd eq
  exact Prod.ext (Prod.ext ex em) ei

theorem split_inj : Injective (splitTag (X := X) (m := m) (i := i)) := by
  have h : LeftInverse flat (splitTag (X := X) (m := m) (i := i)) := by
    intro p
    exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply p.2)
  exact h.injective

def packTag (a : (G × Fin (m*j)) × Fin m) : (G × Equiv.Perm (Fin m)) × Fin j :=
  let y : Fin m × Fin j := finProdFinEquiv.symm a.1.2
  ((a.1.1,Equiv.swap a.2 y.1),y.2)

def unpackTag (a : ((G × Equiv.Perm (Fin m)) × Fin j) × Fin m) : G × Fin (m*j) :=
  (a.1.1.1,finProdFinEquiv (a.1.1.2 a.2,a.1.2))

variable [MeasurableSpace X] [Countable G]

theorem packs_iff : Packs (G × Equiv.Perm (Fin m)) (X × Fin m) i j ↔ Packs G X (m*i) (m*j) := by
  constructor
  · rintro ⟨l,fin,meas,inj⟩
    let u := splitTag (X := X) (m := m) (i := i)
    have mv : Measurable (fun p : X × Fin (m*i) => (finProdFinEquiv.symm p.2 : Fin m × Fin i)) :=
      (measurable_of_finite finProdFinEquiv.symm).comp measurable_snd
    have mu : Measurable u := (measurable_fst.prodMk mv.fst).prodMk mv.snd
    let a : Code G X (m*i) (m*j) := fun p => unpackTag (l (u p),(u p).1.2)
    have ma : BorelChoice (l ∘ u) := fun t => (meas t).preimage mu
    have mb : BorelChoice (fun p => (u p).1.2) := fun t => mu.fst.snd (measurableSet_singleton t)
    refine ⟨a,?_,(ma.prod mb).comp unpackTag,?_⟩
    · apply ((fin.prod (finite_univ (α := Fin m))).image unpackTag).subset
      rintro _ ⟨p,rfl⟩
      exact ⟨(l (u p),(u p).1.2),⟨mem_range_self _,mem_univ _⟩,rfl⟩
    · exact flat_inj.comp (inj.comp (split_inj (m := m) (i := i)))
  · rintro ⟨l,fin,meas,inj⟩
    let u := flat (X := X) (m := m) (i := i)
    have mu : Measurable u := measurable_fst.fst.prodMk
      ((measurable_of_finite finProdFinEquiv).comp (measurable_fst.snd.prodMk measurable_snd))
    let a : Code (G × Equiv.Perm (Fin m)) (X × Fin m) i j := fun p => packTag (l (u p),p.1.2)
    have ma : BorelChoice (l ∘ u) := fun t => (meas t).preimage mu
    have mb : BorelChoice (fun p : (X × Fin m) × Fin i => p.1.2) :=
      fun t => measurable_fst.snd (measurableSet_singleton t)
    refine ⟨a,?_,(ma.prod mb).comp packTag,?_⟩
    · apply ((fin.prod (finite_univ (α := Fin m))).image packTag).subset
      rintro _ ⟨p,rfl⟩
      exact ⟨(l (u p),p.1.2),⟨mem_range_self _,mem_univ _⟩,rfl⟩
    · have eq : flat ∘ dispatch a = dispatch l ∘ u := by
        funext p
        let v : Fin m × Fin j := finProdFinEquiv.symm (l (u p)).2
        change ((l (u p)).1 • p.1.1,finProdFinEquiv (Equiv.swap p.1.2 v.1 p.1.2,v.2)) =
          ((l (u p)).1 • p.1.1,(l (u p)).2)
        rw [Equiv.swap_apply_left,Prod.mk.eta]
        exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply _)
      have he : Injective (flat ∘ dispatch a) := eq.symm ▸ inj.comp flat_inj
      exact he.of_comp

end Copies
end Paper7
