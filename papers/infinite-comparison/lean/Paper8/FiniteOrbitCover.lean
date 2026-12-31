import Paper8.PointCover
import Paper8.TowerFamilies
import Paper8.UniformCovers

/-! §5, finite kernel orbits. Take one more translate of the return
set than the orbit bound. Its quotient labels separate the different
translates, while every possible source lies in one kernel orbit. -/

open Finset
open scoped Classical
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] [Infinite Q] [MulAction G X]

/-- The same move set works for every point. Only the upper bound on
the orbit cardinalities is needed. -/
theorem finite_orbit_count (π : G →* Q) (hs : Function.Surjective π)
    {b : ℕ} (bound : ∀ x : X, ∃ R : Finset X, (↑R : Set X) = MulAction.orbit π.ker x ∧ R.card ≤ b)
    {F : Finset G} {C : Set X} (hf : ReturnCover F C) :
    ∃ D : Finset G, ∀ x : X,
      (sourcePoints π D Set.univ x).card < (targetPairs π D C x).card := by
  obtain ⟨q,dis⟩ := translate_apart (F.image π) (b+1)
  choose t ht using fun i => hs (q i)
  let D := univ.image fun a : F × Fin (b+1) => a.1.val * t a.2
  refine ⟨D,fun x => ?_⟩
  obtain ⟨R,he,hr⟩ := bound x
  have sub : sourcePoints π D Set.univ x ⊆ R := by
    intro y hy
    simp only [sourcePoints,mem_filter,mem_image] at hy
    obtain ⟨g,hg,rfl⟩ := hy.1
    change g • x ∈ (↑R : Set X)
    rw [he]
    exact MulAction.mem_orbit_iff.mpr ⟨⟨g,kernelDiff_ker π D g hg⟩,rfl⟩
  choose f hmem hit using fun i => hf (t i • x)
  let d (i : Fin (b+1)) := f i * t i
  have pair (i : Fin (b+1)) : (π (d i),d i • x) ∈ targetPairs π D C x := by
    apply mem_image_of_mem (fun a : G => (π a, a • x))
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(⟨_,hmem i⟩,i),mem_univ _,rfl⟩,
      by rw [show d i = f i * t i from rfl,mul_smul]; exact hit i⟩
  let code (i : Fin (b+1)) : targetPairs π D C x := ⟨_,pair i⟩
  have hinj : Function.Injective code := by
    intro i j eq
    have heq : π (d i) = π (d j) := congrArg (fun z => z.val.1) eq
    simp only [d,map_mul,ht] at heq
    exact dis i j ⟨_,mem_image_of_mem _ (hmem i)⟩ ⟨_,mem_image_of_mem _ (hmem j)⟩ heq
  have lower := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fin,Fintype.card_coe] at lower
  exact ((card_le_card sub).trans hr).trans_lt (Nat.lt_of_succ_le lower)

/-- The finite-orbit case in §5 uses Proposition 2(a) on the whole space. -/
theorem finite_orbit_cover [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]
    (π : G →* Q) (hs : Function.Surjective π)
    {b : ℕ} (bound : ∀ x : X, ∃ R : Finset X, (↑R : Set X) = MulAction.orbit π.ker x ∧ R.card ≤ b)
    (hm : MulAction.IsMinimal G X) {O : Set X} (ho : IsOpen O) (hne : O.Nonempty) :
    UniformCovers π O := by
  obtain ⟨C,F,hc,hco,hf⟩ := compact_return hm ho hne
  obtain ⟨D,cnt⟩ := finite_orbit_count π hs bound hf
  apply uniform_of_global
  exact ⟨D.image π,point_quotient_cover π (D := D) isCompact_univ isOpen_univ
    Set.Subset.rfl hc ho hco (fun _ hd => mem_image_of_mem _ hd) (fun x _ => cnt x)⟩

end Paper8
