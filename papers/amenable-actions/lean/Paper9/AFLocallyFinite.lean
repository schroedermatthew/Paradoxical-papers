import Paper9.GermUnion
import Paper9.ShiftDefs
import Paper9.EmbedDefs

/-! Theorem D, first assertion. No restriction on the topology
of the fixed sets is imposed. -/

open Set TopologicalSpace
noncomputable section
namespace Paper9.Germ
variable {G X : Type} [Group G] [TopologicalSpace X]
variable [MulAction G X] [ContinuousConstSMul G X] [T2Space X]

def subgroup (X : Type) [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X] (D : Subgroup G) (fin : (D : Set G).Finite) :
    Tame X := by
  let R (x y : X) := ∃ g ∈ D, g • x = y
  have sub (x : X) : {y | R x y} ⊆ (fun g : G => g • x) '' (D : Set G) := fun _ h => h
  refine ⟨R,⟨fun x => ⟨1,D.one_mem,one_smul G x⟩,?_,?_⟩,?_,
    fun x => (fin.image _).subset (sub x),
    ⟨(D : Set G).ncard,fun x => (ncard_le_ncard (sub x) (fin.image _)).trans
      (ncard_image_le (hs := fin))⟩,?_⟩
  · rintro x _ ⟨g,hg,rfl⟩
    exact ⟨g⁻¹,D.inv_mem hg,inv_smul_smul _ _⟩
  · rintro x _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨h*g,D.mul_mem hh hg,mul_smul _ _ _⟩
  · have eq : {p : X × X | R p.1 p.2} =
        ⋃ g ∈ (D : Set G), {p : X × X | g • p.1 = p.2} := by
      ext p; simp [R]
    rw [eq]
    exact fin.isClosed_biUnion (fun g _ => isClosed_eq
      ((continuous_const_smul g).comp continuous_fst) continuous_snd)
  · rintro x _ ⟨g,hg,rfl⟩
    exact ⟨Homeomorph.smul g,rfl,fun z => ⟨g,hg,rfl⟩⟩

end Paper9.Germ
namespace Paper9
variable {G X : Type} [Group G] [Countable G] [TopologicalSpace X]
variable [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [CompactSpace X]
  [ZeroDimensionalSpace X] [SecondCountableTopology X]

theorem theoremD_AF (hf : LocallyFiniteGroup G) : IsAF (Embed.Orbit (X := X) G) := by
  classical
  obtain ⟨f,e⟩ := (countable_univ (α := G)).exists_eq_range univ_nonempty
  let F (n : ℕ) := (Finset.range n).image f
  let D (n : ℕ) := Subgroup.closure (F n : Set G)
  let E (n : ℕ) := Germ.subgroup X (D n) (hf (F n))
  have inc (n : ℕ) : D n ≤ D (n+1) :=
    Subgroup.closure_mono (Finset.image_mono f (Finset.range_mono (Nat.le_succ n)))
  have eq : Embed.Orbit (X := X) G = fun x y => ∃ n, (E n).r x y := by
    funext x y
    apply propext
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨n,rfl⟩ := (show g ∈ range f by rw [← e]; exact mem_univ _)
      exact ⟨n+1,f n, Subgroup.subset_closure (Finset.mem_image_of_mem f
        (Finset.mem_range.mpr (Nat.lt_succ_self n))),rfl⟩
    · rintro ⟨_,g,_,h⟩
      exact ⟨g,h⟩
  rw [eq]
  apply Germ.proposition8
  rintro n x y ⟨g,hg,h⟩
  exact ⟨g,inc n hg,h⟩

end Paper9
