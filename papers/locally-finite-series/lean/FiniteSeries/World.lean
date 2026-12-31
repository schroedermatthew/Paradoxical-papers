import FiniteSeries.Model

/-! # §6.1 and §6.4. Both examples as generated subgroups in a semidirect product -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)

def action : Q →* MulAut Base where
  toFun q := shift (χ q).toAdd
  map_one' := by
    ext x <;> simp [shift]
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    change shift (χ (a*b)).toAdd x = shift (χ a).toAdd (shift (χ b).toAdd x)
    simp [shift,sub_add_eq_sub_sub]

abbrev World := SemidirectProduct Base Q (action χ)

def group : Subgroup (World χ) :=
  Subgroup.closure (Set.range inr ∪ (inl '' gen 0))

def up : Q →* group χ :=
  (inr : Q →* World χ).codRestrict (group χ) (fun q =>
    Subgroup.subset_closure (.inl ⟨q,rfl⟩))

def put (x : Base) (h : x ∈ gen 0) : group χ :=
  ⟨inl x,Subgroup.subset_closure (.inr ⟨x,h,rfl⟩)⟩

def proj : group χ →* Q := rightHom.comp (group χ).subtype

theorem surj : Function.Surjective (proj χ) := fun q => ⟨up χ q,rfl⟩

theorem bounded (x : group χ) : ∃ n, x.val.left ∈ window n := by
  obtain ⟨g,hg⟩ := x
  induction hg using Subgroup.closure_induction with
  | mem x h =>
    rcases h with ⟨a,rfl⟩|⟨b,h,rfl⟩
    · exact ⟨0,(window 0).one_mem⟩
    exact ⟨0,Subgroup.subset_closure h⟩
  | one => exact ⟨0,(window 0).one_mem⟩
  | mul x y _ _ a b =>
    obtain ⟨i,l⟩ := a
    obtain ⟨j,r⟩ := b
    let z := (χ x.right).toAdd
    exact ⟨max i (j+z.natAbs),(window _).mul_mem (window_mono (le_max_left _ _) l)
      (window_mono (le_max_right _ _) (shift_mem r z))⟩
  | inv x _ a =>
    obtain ⟨i,h⟩ := a
    exact ⟨_,shift_mem ((window i).inv_mem h) (χ x.right⁻¹).toAdd⟩

instance [Group.FG Q] : Group.FG (group χ) := by
  obtain ⟨S,e⟩ := Group.isMulFG_iff.mp (inferInstance : Group.FG Q)
  apply Subgroup.isMulFG_iff_finite.mpr
  let Z := (inr : Q →* World χ) '' (↑S : Set Q)
  have eq : Subgroup.closure Z = (inr : Q →* World χ).range := by
    unfold Z
    rw [← MonoidHom.map_closure,e,Subgroup.map_top]
  refine ⟨Z ∪ (inl '' gen 0),(S.finite_toSet.image _).union ((gen_finite 0).image _),?_⟩
  unfold group
  rw [Subgroup.closure_union,Subgroup.closure_union,eq]
  have a : Set.range (inr : Q →* World χ) = ↑(inr : Q →* World χ).range := rfl
  rw [a,Subgroup.closure_eq]

theorem countable_fg {G : Type} [Group G] [Group.FG G] : Countable G := by
  obtain ⟨S,e⟩ := Group.isMulFG_iff.mp (inferInstance : Group.FG G)
  let D := (Alphabet.symmetrize S).words
  have h : ∀ g ∈ (↑S : Set G), D.inside g := by
    intro g hg
    refine ⟨1,?_⟩
    change g ∈ (Alphabet.symmetrize S).T^1
    rw [pow_one]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have i := D.inner_closure h
  rw [e] at i
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n => (D.B n).finite_toSet.countable)).mono
  intro g _
  exact Set.mem_iUnion.mpr (i g (Subgroup.mem_top _))

instance [Group.FG Q] : Countable (group χ) := countable_fg

end FiniteSeries.Model
