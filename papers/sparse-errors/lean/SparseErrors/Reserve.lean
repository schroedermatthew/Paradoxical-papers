import SparseErrors.ClassSample
import SparseErrors.Rank
import SparseErrors.Tiles

/-! # Borel reserves in cells whose boundary is small -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Accounting
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable {D : Finset G} (u : Approximation X D) (S : Finset G) (k : ℕ)

def spoiled : Set X := {x | (block u x).card ≤ 2*k*(edge S u x).card}

theorem spoiled_iff {x y : X} (r : u.rel x y) :
    x ∈ spoiled u S k ↔ y ∈ spoiled u S k := by
  simp only [spoiled,mem_ofPred_eq,edge,same_block u r]

theorem mem_part (A : Set X) (x y : X) : y ∈ part u A x ↔ y ∈ block u x ∧ y ∈ A :=
  Finset.mem_filter

theorem part_edge (x : X) : part u (errors u.rel S) x = edge S u x := by
  ext y
  rw [mem_part,edge,Finset.mem_filter]
  rfl

theorem positive_block (x : X) : 0 < (block u x).card :=
  Finset.card_pos.mpr ⟨x,(mem_block _ _ _).mpr (u.eqv.refl _)⟩

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem measurable_spoiled : MeasurableSet (spoiled u S k) := by
  let e (x : X) : ℝ := if x ∈ errors u.rel S then 1 else 0
  have m : Good e := Good.branch (u.borel.errors_measurable S) Good.one Good.zero
  have a (x) : total u e x = ((edge S u x).card : ℝ) := by
    unfold total e
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [← part_edge u S x]; rfl
  have b (x) : total u (fun _ => 1) x = ((block u x).card : ℝ) := by simp [total]
  have eq : spoiled u S k = {x | total u (fun _ => 1) x ≤ ((2*k : ℕ) : ℝ) * total u e x} := by
    ext x
    simp only [spoiled,mem_ofPred_eq,a,b,← Nat.cast_mul,Nat.cast_le]
  rw [eq]
  exact measurableSet_le (total_good u _ Good.one).meas
    (measurable_const.mul (total_good u _ m).meas)

/-- Pick a fixed fraction of every good class by the independent labels.
Only a countable list of finite color sets needs to be distinguished. -/
theorem reserve :
    ∃ R : Set X, MeasurableSet R ∧ R ⊆ (spoiled u S k)ᶜ ∧
      ∀ x ∉ spoiled u S k, (part u R x).card = (block u x).card / (2*k) := by
  obtain ⟨c,mc,ind⟩ := Priority.independent (X := X) D
  have inj (x) : InjOn c ↑(block u x) := by
    intro y hy z hz e
    obtain ⟨d,hd,rfl⟩ := u.moves _ _ (u.eqv.trans (u.eqv.symm
      ((mem_block _ _ _).mp hy)) ((mem_block _ _ _).mp hz))
    exact (not_not.mp fun ne => ind y d hd ne e.symm).symm
  let W (x) := (block u x).image c
  have code (i : ℕ) : Measurable fun x => i ∈ W x := by
    have eq : (fun x => i ∈ W x) =
        fun x => ∃ g : ↥D, u.rel x (g.val • x) ∧ c (g.val • x) = i := by
      funext x
      apply propext
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        have r := (mem_block _ _ _).mp hy
        obtain ⟨g,hg,rfl⟩ := u.moves _ _ r
        exact ⟨⟨g,hg⟩,r,rfl⟩
      rintro ⟨g,h,e⟩
      exact Finset.mem_image.mpr ⟨_,(mem_block _ _ _).mpr h,e⟩
    rw [eq]
    exact Measurable.exists fun g : ↥D =>
      (u.borel.mem.comp (measurable_id.prodMk (measurable_const_smul g.val))).and
        ((mc.comp (measurable_const_smul g.val)).eq measurable_const)
  have mw (T : Finset ℕ) : Measurable fun x => W x = T := by
    simp_rw [Finset.ext_iff]
    exact Measurable.forall fun i => (code i).iff measurable_const
  choose Q hQ using fun T : Finset ℕ =>
    Finset.exists_subset_card_eq (Nat.div_le_self T.card (2*k))
  let R := {x | x ∉ spoiled u S k ∧ c x ∈ Q (W x)}
  refine ⟨R,?_,fun _ h => h.1,?_⟩
  · have eq : R = (spoiled u S k)ᶜ ∩ {x | ∃ T : Finset ℕ, W x = T ∧ c x ∈ Q T} := by
      ext x
      simp [R]
    rw [eq]
    exact (measurable_spoiled u S k).compl.inter (Measurable.exists fun T =>
      (mw T).and ((Q T).finite_toSet.measurableSet.mem.comp mc)).setOf
  intro x good
  have eq : (part u R x).image c = Q (W x) := by
    ext i
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hy,_,m⟩ := (mem_part u R x y).mp hy
      simpa only [W,← same_block u ((mem_block _ _ _).mp hy)] using m
    intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ((hQ _).1 h)
    have r := (mem_block _ _ _).mp hy
    exact Finset.mem_image.mpr ⟨_,(mem_part u R x y).mpr
      ⟨hy,fun e => good ((spoiled_iff u S k r).mpr e),
       by simpa only [W,← same_block u r] using h⟩,rfl⟩
  have small : InjOn c ↑(part u R x) := (inj x).mono fun y h => ((mem_part u R x y).mp h).1
  rw [← Finset.card_image_of_injOn small,eq,(hQ _).2]
  unfold W
  rw [Finset.card_image_of_injOn (inj x)]

end SparseErrors.Tiles
