import Mathlib.GroupTheory.Schreier
import Paper9.Isolation

/-! Section 5.3. Local finiteness survives finite-index extensions. -/

namespace Paper9

/-- The intersection with each finitely generated subgroup H has finite
index in H. Schreier's lemma makes it finitely generated, so local
finiteness inside A makes the intersection finite. -/
theorem finiteIndex_local {G : Type} [Group G] (A : Subgroup G) [A.FiniteIndex]
    (hf : LocallyFiniteGroup A) : LocallyFiniteGroup G := by
  intro S
  let H := Subgroup.closure (S : Set G)
  let K := A.subgroupOf H
  have : Group.FG H := Subgroup.isMulFG_iff.mpr ⟨S, rfl⟩
  have : K.FiniteIndex := inferInstance
  have : Group.FG K := K.fg_of_index_ne_zero
  let f : K →* A := (H.subtype.comp K.subtype).codRestrict A (fun x => x.property)
  obtain ⟨T,hT⟩ := Subgroup.exists_of_isMulFG f.range
  have hfin : (f.range : Set A).Finite := hT ▸ hf T
  have : Finite f.range := hfin.to_subtype
  have : Finite K := Finite.of_injective f.rangeRestrict (by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun a => a.val.val) e)))
  have : Finite H := Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := K)).symm
  exact Set.finite_coe_iff.mp this

/-- In a finite group the entire complement of H is a finite hitting set. -/
theorem conditionI_of_finite (G : Type) [Group G] [Finite G] : ConditionI G := by
  classical
  intro H
  let D := (Set.toFinite (H : Set G)ᶜ).toFinset
  have hd (x : G) : x ∈ D ↔ x ∉ H := by simp [D]
  refine ⟨D, fun d => (hd d).mp, ?_⟩
  intro L h
  obtain ⟨d, hL, hH⟩ := Set.exists_of_ssubset (show (H : Set G) ⊂ L from h)
  exact ⟨d, (hd d).mpr hH, hL⟩

end Paper9
