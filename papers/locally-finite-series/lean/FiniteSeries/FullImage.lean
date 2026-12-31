import FiniteSeries.Membership
import FiniteSeries.Candidates

/-! # §6.2. The entire reflection image is finite for all candidate quotients -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)

variable {P : Type} [Group P] (π : group χ →* P)

theorem full_orbit (p : Rows.Candidate P) (t : group χ) (x : reflections χ) :
    (Set.range (fun i : ℤ => π (Rows.move t i x).val)).Finite := by
  have f (a : group χ) := Rows.all_finite π a x (fun Y fin sub =>
    locally_finite χ Y fin (fun _ h => le_kernel χ (sub h))) p
  apply ((f t).union (f t⁻¹)).subset
  rintro _ ⟨i,rfl⟩
  cases i with
  | ofNat n => exact .inl ⟨n,rfl⟩
  | negSucc n =>
    right
    refine ⟨n+1,?_⟩
    simp only [Rows.orbit,Rows.move,zpow_natCast,zpow_negSucc,inv_pow]

theorem image_finite (q : Q) (u : (χ q).toAdd = 1) (p : Rows.Candidate P) :
    (π '' (↑(reflections χ) : Set (group χ))).Finite := by
  let t := up χ q
  let V (x : reflections χ) := Set.range (fun i : ℤ => π (Rows.move t i x).val)
  have s (x) : V x ⊆ π '' (↑(reflections χ) : Set (group χ)) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(Rows.move t i x).property,rfl⟩
  obtain ⟨Y,sub,f,h⟩ := ((full_orbit χ π p t (a χ)).union
    (full_orbit χ π p t (b χ))).exists_subset_finite_image_eq (union_subset (s _) (s _))
  let H := (Subgroup.closure Y).map π
  have lv : V (a χ) ∪ V (b χ) ⊆ H := by
    unfold H
    rw [MonoidHom.map_closure,h]
    exact Subgroup.subset_closure
  let D := (H.comap π).map (group χ).subtype
  let F : RowsOnly →* World χ := inl.comp (MonoidHom.inl _ _)
  have le : layer ≤ D.comap F := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · change F (A i).1 ∈ D
      apply Subgroup.mem_map.mpr
      refine ⟨(Rows.move t i (a χ)).val,?_,?_⟩
      · exact lv (.inl ⟨i,rfl⟩)
      have r := run χ q u i (A 0)
      rw [shift_A,zero_add] at r
      exact r
    change F (B i).1 ∈ D
    apply Subgroup.mem_map.mpr
    refine ⟨(Rows.move t i (b χ)).val,?_,?_⟩
    · exact lv (.inr ⟨i,rfl⟩)
    have r := run χ q u i (B 0)
    rw [shift_B,zero_add] at r
    exact r
  have fin : (↑H : Set P).Finite :=
    (locally_finite χ Y f (fun _ r => le_kernel χ (sub r))).image π
  apply fin.subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,m⟩ := (refl_iff χ _).mp hx
  obtain ⟨a,ha,e⟩ := le ((membership χ q u x.val).mp x.property).1
  have eq : a = x := by
    apply Subtype.ext
    exact e.trans (SemidirectProduct.ext (Prod.ext rfl m.symm) l.symm)
  exact eq ▸ (show π a ∈ H from ha)

#print axioms image_finite
end FiniteSeries.Model
