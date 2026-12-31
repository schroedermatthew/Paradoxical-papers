import SparseErrors.Six
import SparseErrors.Spread

/-! # §§4.2 and 5.2. Vertical translations and arbitrary relations on a slice -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Vertical
open MeasureTheory

abbrev GroupOf (G : Type) := G × Multiplicative ℤ

scoped instance : MulAction (GroupOf G) (X × ℤ) where
  smul g x := (g.1 • x.1,g.2.toAdd + x.2)
  one_smul _ := Prod.ext (one_smul _ _) (zero_add _)
  mul_smul _ _ _ := Prod.ext (mul_smul _ _ _) (add_assoc _ _ _)

scoped instance [MeasurableConstSMul G X] : MeasurableConstSMul (GroupOf G) (X × ℤ) where
  measurable_const_smul g := ((measurable_const_smul g.1).comp measurable_fst).prodMk
    ((measurable_of_countable (fun z : ℤ => g.2.toAdd + z)).comp measurable_snd)

def level (k : ℤ) : Set (X × ℤ) := {x | x.2 = k}

theorem level_measurable (k : ℤ) : MeasurableSet (level (X := X) k) :=
  (measurable_snd.eq measurable_const).setOf

omit [MeasurableSpace X] in
theorem copy (k : ℤ) (x y : X) :
    (y,k) ∈ MulAction.orbit (GroupOf G) (x,k) ↔ y ∈ MulAction.orbit G x := by
  constructor
  · rintro ⟨g,e⟩
    exact ⟨g.1,congrArg Prod.fst e⟩
  rintro ⟨g,e⟩
  exact ⟨(g,1),Prod.ext e (zero_add _)⟩

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

private theorem reach {Y P : Type} {s : Finset P} {f : P → Y}
    {y : Y} (h : ∃ i ∈ s, f i = y) : y ∈ s.image f := Finset.mem_image.mpr h

theorem slice (k : ℤ) (h : ℕ) (pos : 0 < h) :
    ∃ L : Finset (GroupOf G), ∃ m,
      BorelTransfer L (level (X := X) k) Set.univ h m := by
  let a := fun i : ℕ => ((1 : G),Multiplicative.ofAdd ((i:ℤ)+1))
  let u (x : X × ℤ) (i : ℕ) := (x.1,(i:ℤ)+1+x.2)
  let P (x) := (Finset.range h).image (u x)
  have card (x) : (P x).card = h := by
    have inj : Function.Injective (u x) := by
      intro i j e
      have z := congrArg Prod.snd e
      simp [u] at z
      exact z
    unfold P
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  refine ⟨(Finset.range h).image a,uniform_transfer (level_measurable k) (Set.subset_univ _)
    _ h pos P (fun y => {(y.1,k)}) ?_ (fun x _ => Finset.card_pos.mp ((card x).symm ▸ pos)) ?_⟩
  · simp only [P,Finset.mem_image]
    apply Measurable.exists
    intro i
    exact measurable_const.and
      (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_of_countable (fun z : ℤ => (i:ℤ)+1+z)).comp
          (measurable_snd.comp measurable_fst))).eq measurable_snd)
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨trivial,reach ⟨_,Finset.mem_image_of_mem a hi,
      Prod.ext (one_smul _ _) rfl⟩,
    Finset.mem_singleton.mpr (Prod.ext rfl hx),by rw [Finset.card_singleton,Nat.mul_one,card]⟩

theorem slice_density (k : ℤ) {B : ℕ → Finset (GroupOf G)} (f : LeftFolner B) :
    Tendsto (fun j => density (level (X := X) k) (B j)) atTop (𝓝 0) :=
  density_zero (slice k) B f

omit [StandardBorelSpace X] [MeasurableConstSMul G X] in
/-- The vertical translates of one level have equal mass and partition the space. -/
theorem no_probability (ν : Measure (X × ℤ)) [IsProbabilityMeasure ν]
    (inv : PartialInvariant (GroupOf G) Set.univ ν) : False := by
  have same (k : ℤ) : ν (level k) = ν (level 0) := by
    have h := inv ((1 : G),Multiplicative.ofAdd k)
    have full (g : GroupOf G) : inside (Set.univ : Set (X × ℤ)) g = Set.univ := by
      ext; simp [inside]
    rw [full,full,Measure.restrict_univ] at h
    rw [← h.measure_preimage (level_measurable k).nullMeasurableSet]
    congr 1
    ext x
    change k + x.2 = k ↔ x.2 = 0
    omega
  have total : ∑' k : ℤ, ν (level (X := X) k) = 1 := by
    rw [← measure_iUnion (fun i j ne => Set.disjoint_left.mpr
      fun x (hi : x.2 = i) (hj : x.2 = j) => ne (hi.symm.trans hj)) level_measurable,
      show (⋃ k, level (X := X) k) = Set.univ by ext; simp [level],measure_univ]
  simp_rw [same] at total
  by_cases z : ν (level (X := X) 0) = 0
  · simp [z] at total
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero z] at total
    exact ENNReal.top_ne_one total

end Vertical
end SparseErrors
