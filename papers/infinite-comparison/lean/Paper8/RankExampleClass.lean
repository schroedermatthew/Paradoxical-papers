import Paper8.RankExampleJordan
import Mathlib.GroupTheory.FreeGroup.Basic

/-! §7.4. The Jordan-block group has nilpotency class at most c.
The homomorphism from the free group therefore descends to the free
nilpotent quotient of class c. -/

open SemidirectProduct
open scoped commutatorElement
noncomputable section
namespace Paper8.Jordan
variable {c : ℕ}

def tailSpace (c k : ℕ) : Subgroup (X c) where
  carrier := {x | ∀ i : Fin c, i.val < k → x.toAdd i = 0}
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy i hi := show x.toAdd i + y.toAdd i = 0 by rw [hx i hi,hy i hi,add_zero]
  inv_mem' {x} hx i hi := show -x.toAdd i = 0 by rw [hx i hi,neg_zero]

def first (i : Fin c) (hi : i.val = 0) : Target c →* Z :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (g.left.toAdd i)) (fun x y => by
    change Multiplicative.ofAdd (x.left.toAdd i + (action c x.right y.left).toAdd i) =
      Multiplicative.ofAdd (x.left.toAdd i + y.left.toAdd i)
    rw [stable_prefix y.left 0 (by intro j hj; omega) x.right i hi.le])

theorem conj_translation (g : Target c) (v : X c) :
    ⁅g,(inl v : Target c)⁆ = inl (action c g.right v * v⁻¹) := by
  have e : g * inl v = inl (action c g.right v) * g := by
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [mul_left]
    change g.left * action c g.right v = action c g.right v * action c 1 g.left
    rw [map_one,MulAut.one_apply,mul_comm]
  rw [commutatorElement_def,e,mul_assoc _ g,mul_inv_cancel,mul_one,map_mul,map_inv]

theorem lower_tail (c k : ℕ) : (⊤ : Subgroup (Target c)).lowerCentralSeries (k+1) ≤
    (tailSpace c (k+1)).map inl := by
  induction k with
  | zero =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    have mem : ⁅g,h⁆ ∈ (inl : X c →* Target c).range := by
      rw [range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm,mul_comm]
    obtain ⟨x,hx⟩ := mem
    refine ⟨x,?_,hx⟩
    intro i hi
    let f := first i (by omega)
    have eq : f (inl x) = 1 := by
      rw [hx,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
    exact eq
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
    apply Subgroup.commutator_le.mpr
    intro g _ h hh
    obtain ⟨x,hx,rfl⟩ := ih hh
    rw [conj_translation]
    refine ⟨_,?_,rfl⟩
    intro i hi
    change (action c g.right x).toAdd i + -x.toAdd i = 0
    rw [stable_prefix x (k+1) hx _ i (by omega),add_neg_cancel]

theorem lower_eq_bot (hc : 0 < c) :
    (⊤ : Subgroup (Target c)).lowerCentralSeries c = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have sub := lower_tail c (c-1)
  rw [Nat.sub_add_cancel hc] at sub
  obtain ⟨x,hx,rfl⟩ := sub hg
  have e : x = 1 := Multiplicative.toAdd.injective (funext fun i => hx i i.isLt)
  rw [e,map_one]
  exact Subgroup.one_mem _

abbrev F := FreeGroup (Fin 2)
abbrev relations (c : ℕ) := (⊤ : Subgroup F).lowerCentralSeries c
abbrev Factor (c : ℕ) := F ⧸ relations c
abbrev proj (c : ℕ) := QuotientGroup.mk' (relations c)

theorem central_factor (c : ℕ) : Subgroup.upperCentralSeries (Factor c) c = ⊤ := by
  apply Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp
  have e : (relations c).map (proj c) = ⊥ := by
    apply (Subgroup.map_eq_bot_iff _).mpr
    rw [proj,QuotientGroup.ker_mk']
  unfold relations at e
  rw [Subgroup.map_lowerCentralSeries,Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at e
  exact e

theorem descends (hc : 0 < c) (f : F →* Target c) : relations c ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff,relations,Subgroup.map_lowerCentralSeries]
  exact eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_mono c le_top).trans (lower_eq_bot hc).le)

end Paper8.Jordan
