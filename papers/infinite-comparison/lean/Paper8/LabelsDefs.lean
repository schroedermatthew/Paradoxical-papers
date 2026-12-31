import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactness.Compact

/-! §1 and §9. A return cover uses a finite set of group elements.
Its multiplicity is the maximum size of a fiber of the quotient map.
The least possible multiplicity is attained on every nonempty open set. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

def ReturnCover (F : Finset G) (V : Set X) : Prop :=
  ∀ x : X, ∃ g ∈ F, g • x ∈ V

theorem ReturnCover.nonempty [Nonempty X] {F : Finset G} {V : Set X}
    (hc : ReturnCover F V) : F.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g,hg,_⟩ := hc x
  exact ⟨g,hg⟩

variable (π : G →* Q)

/-- Only labels in π(F) can have nonzero fiber size. -/
def repetitions (F : Finset G) : ℕ :=
  (F.image π).sup fun q => (F.filter fun g => π g = q).card

theorem repetitions_le_iff (F : Finset G) (r : ℕ) :
    repetitions π F ≤ r ↔ ∀ q, (F.filter fun g => π g = q).card ≤ r := by
  rw [repetitions, Finset.sup_le_iff]
  refine ⟨fun h q => ?_, fun h q _ => h q⟩
  by_cases hq : q ∈ F.image π
  · exact h q hq
  · have he : (F.filter fun g => π g = q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      exact hq (mem_image.mpr ⟨g,mem_filter.mp hg⟩)
    simp [he]

theorem repetitions_le_one (F : Finset G) :
    repetitions π F ≤ 1 ↔ Set.InjOn π (↑F : Set G) := by
  rw [repetitions_le_iff]
  constructor
  · intro h x hx y hy he
    exact card_le_one.mp (h (π y)) x (mem_filter.mpr ⟨hx, he⟩)
      y (mem_filter.mpr ⟨hy, rfl⟩)
  · intro hinj q
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
    exact hinj h₁ h₃ (h₂.trans h₄.symm)

/-- This infimum is a minimum whenever there exists a return cover. -/
def mπ (V : Set X) : ℕ :=
  sInf {n : ℕ | ∃ F : Finset G, ReturnCover F V ∧ repetitions π F = n}

theorem mπ_le {V : Set X} {F : Finset G} (hc : ReturnCover F V) :
    mπ π V ≤ repetitions π F :=
  Nat.sInf_le (s := {n : ℕ | ∃ F : Finset G, ReturnCover F V ∧ repetitions π F = n})
    ⟨F,hc,rfl⟩

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul G X]
    (hmin : ∀ (x : X) (V : Set X), IsOpen V → V.Nonempty → ∃ g : G, g • x ∈ V)
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty)

include hmin hV hne

theorem exists_return_cover : ∃ F : Finset G, ReturnCover F V := by
  let U (g : G) := (fun x : X => g • x) ⁻¹' V
  have ho (g : G) : IsOpen (U g) := hV.preimage (continuous_const_smul g)
  have hu : Set.univ ⊆ ⋃ g, U g := fun x _ => Set.mem_iUnion.mpr (hmin x V hV hne)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho hu
  refine ⟨F,fun x => ?_⟩
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ x))
  obtain ⟨h₁,h₂⟩ := Set.mem_iUnion.mp hg
  exact ⟨g,h₁,h₂⟩

theorem mπ_attained : ∃ F : Finset G, ReturnCover F V ∧ repetitions π F = mπ π V := by
  obtain ⟨F,hF⟩ := exists_return_cover hmin hV hne
  exact Nat.sInf_mem (s := {n : ℕ | ∃ F : Finset G, ReturnCover F V ∧ repetitions π F = n})
    ⟨_, F,hF,rfl⟩

theorem mπ_pos : 0 < mπ π V := by
  let : Nonempty X := hne.to_type
  obtain ⟨F,hF,he⟩ := mπ_attained π hmin hV hne
  obtain ⟨g,hg⟩ := hF.nonempty
  have hc := (repetitions_le_iff π F _).mp he.le (π g)
  refine lt_of_lt_of_le ?_ hc
  exact card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩

theorem mπ_one_iff :
    mπ π V = 1 ↔ ∃ F : Finset G, ReturnCover F V ∧ Set.InjOn π (↑F : Set G) := by
  constructor
  · intro h
    obtain ⟨F,hF,he⟩ := mπ_attained π hmin hV hne
    exact ⟨F,hF,(repetitions_le_one π F).mp (he.trans h).le⟩
  · rintro ⟨F,hF,hi⟩
    exact Nat.le_antisymm ((mπ_le π hF).trans ((repetitions_le_one π F).mpr hi))
      (mπ_pos π hmin hV hne)

end Paper8
