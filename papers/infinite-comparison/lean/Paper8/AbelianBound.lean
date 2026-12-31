import Paper8.AbelianRational
import Paper8.AbelianScale
import Paper8.AbelianTorsion

/-! Lemma 5. Scale rational coordinates to clear the denominators of
the requested vectors. Lift the entire integral box inside the image,
then absorb all torsion errors from differences in one cell. -/

open Finset TensorProduct
open scoped Classical Pointwise
noncomputable section
namespace Paper8
variable {A ι κ : Type} [AddCommGroup A] [Fintype ι] [Fintype κ]

namespace Abelian

/-- Choose symmetric lifts by adjoining negatives of arbitrary lifts. -/
theorem lifts (f : A →+ (κ → ℚ)) {R : ℤ} (hr : 0 < R) :
    ∃ V : Finset A, V.Nonempty ∧ -V = V ∧
      (∀ v ∈ V, Box R (f v)) ∧ ∀ x : A, Box R (f x) → ∃ v ∈ V, f x = f v := by
  let E := {y : κ → ℚ | Box R y ∧ y ∈ Set.range f}
  have he : E.Finite := (finite_box R).subset fun _ hy => hy.1
  let : Finite E := he.to_subtype
  choose g hg using fun y : E => y.property.2
  let M := (Set.finite_range g).toFinset
  have good (v : A) (h : v ∈ M) : Box R (f v) := by
    obtain ⟨y,rfl⟩ := (Set.finite_range g).mem_toFinset.mp h
    rw [hg]
    exact y.property.1
  have hit (x : A) (hx : Box R (f x)) : ∃ v ∈ M, f x = f v := by
    let y : E := ⟨f x,hx,Set.mem_range_self x⟩
    exact ⟨g y,(Set.finite_range g).mem_toFinset.mpr (Set.mem_range_self y),(hg y).symm⟩
  refine ⟨M ∪ -M,?_,?_,?_,?_⟩
  · obtain ⟨a,ha,_⟩ := hit 0 (by rw [map_zero]; exact fun _ => ⟨0,by simp,by simpa using hr.le⟩)
    exact ⟨a,mem_union_left _ ha⟩
  · ext x
    simp [or_comm]
  · intro v hv
    rcases mem_union.mp hv with h|h
    · exact good v h
    obtain ⟨w,hw,rfl⟩ := mem_neg.mp h
    rw [map_neg]
    exact (good w hw).neg
  · intro x hx
    obtain ⟨a,ha,e⟩ := hit x hx
    exact ⟨a,mem_union_left _ ha,e⟩

/-- Pick one representative of each nonempty cell of the sumset. -/
theorem representatives (f : A →+ (κ → ℚ))
    (tor : ∀ x, f x = 0 → IsOfFinAddOrder x) {V : Finset A}
    {d C R : ℤ} (hd : 0 < d) (hr : 0 < R)
    (hit : ∀ x : A, Box R (f x) → ∃ v ∈ V, f x = f v)
    (P : Finset A) (bound : ∀ a ∈ P, Box (C * (d*R)) ((d:ℚ) • f a)) :
    ∃ T : Finset A, T.card ≤ Fintype.card (Cell κ d C) ∧
      ∀ x ∈ P, ∃ r ∈ T, ∃ v ∈ V, IsOfFinAddOrder (x-r-v) := by
  obtain ⟨code,close⟩ := cells (fun a : P => f a.val) hd hr
    (fun a => bound _ a.property)
  let key := Set.range code
  choose w hw using fun k : key => k.property
  let g (k : key) := (w k).val
  refine ⟨univ.image g,card_image_le.trans ?_,?_⟩
  · rw [card_univ]
    exact Fintype.card_le_of_injective (Subtype.val : key → Cell κ d C) Subtype.val_injective
  intro x hx
  let a : P := ⟨x,hx⟩
  let k : key := ⟨code a,Set.mem_range_self a⟩
  have he : Box R (f (x - g k)) := by
    rw [map_sub]
    exact close a (w k) (hw k).symm
  obtain ⟨v,hv,e⟩ := hit _ he
  exact ⟨g k,mem_image_of_mem _ (mem_univ k),v,hv,tor _ (by rw [map_sub,e,sub_self])⟩

/-- The integral scale on the input does not affect the linear maps. -/
theorem sumset (f : A →+ (κ → ℚ)) (tor : ∀ x, f x = 0 → IsOfFinAddOrder x)
    (α : ι → AddAut A) (ht : FiniteTorsionOrbits α)
    (u : ι → (κ → ℚ) →ₗ[ℚ] (κ → ℚ)) (act : ∀ i x, f (α i x) = u i (f x)) :
    ∃ J : ℕ, 0 < J ∧ ∀ Z : Finset A, ∃ B : Finset A, B.Nonempty ∧ -B = B ∧
      ∀ i, (Z - B + B.image (α i)).card ≤ J * B.card := by
  obtain ⟨d,C,hd,_,bound⟩ := uniform u
  let J := Fintype.card (Cell κ d C) + 1
  refine ⟨J,Nat.succ_pos _,fun Z => ?_⟩
  obtain ⟨m,R,hm,hr,hz⟩ := scale f Z
  let p : A →+ (κ → ℚ) := m • f
  have kernel (x) (h : p x = 0) : IsOfFinAddOrder x :=
    tor x ((smul_eq_zero.mp (show m • f x = 0 from h)).resolve_left hm)
  have action (i x) : p (α i x) = u i (p x) := by
    change m • f (α i x) = u i (m • f x)
    rw [act,map_smul]
  obtain ⟨V,hv,sym,good,hit⟩ := lifts p hr
  apply absorb ht hv sym J
  intro i
  have h (a : A) (ha : a ∈ Z - V + V.image (α i)) :
      Box (C * (d*R)) ((d:ℚ) • p a) := by
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp ha
    obtain ⟨z,hz',v,hv',rfl⟩ := mem_sub.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    rw [map_add,map_sub,action]
    exact bound i R hr _ _ _ (hz z hz') (good v hv') (good w hw)
  obtain ⟨T,ht',cov⟩ := representatives p kernel hd hr hit _ h
  exact ⟨T,Nat.le_succ_of_le ht',cov⟩

end Abelian

/-- Lemma 5, arbitrary finite sets. The denominator and the cell count
are chosen before Z. The argument also permits an empty family. -/
theorem lemma5 [FiniteDimensional ℚ (ℚ ⊗[ℤ] A)]
    (α : ι → AddAut A) (ht : Abelian.FiniteTorsionOrbits α) :
    ∃ J : ℕ, 0 < J ∧ ∀ Z : Finset A, ∃ B : Finset A, B.Nonempty ∧ -B = B ∧
      ∀ i, (Z - B + B.image (α i)).card ≤ J * B.card := by
  obtain ⟨_,f,u,tor,act⟩ := Abelian.rational_coordinates α
  exact Abelian.sumset f (fun x => (tor x).mp) α ht u act

end Paper8
