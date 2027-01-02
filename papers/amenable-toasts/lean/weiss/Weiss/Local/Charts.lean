/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import FOne.Menu
import Weiss.Local.Fields

/-! # Charts from finite menus and a simultaneous coloring

A chart is the fiber over a center for one index of the menu. We keep
the index, even if two fibers agree. The same finite coloring separates
variables sharing a test and variables belonging to the same chart.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local
variable {G X : Type*} [Group G] [MulAction G X] {T : Finset G}
  {n d : ℕ} {x y v : X}

def sites (T : Finset G) (x : X) : Finset X := T.image (fun g => g • x)

theorem mem_sites : y ∈ sites T x ↔ FOne.Adj T x y := mem_image

theorem sites_rev (hs : FOne.SymmMoves T) (h : y ∈ sites T x) : x ∈ sites T y := by
  obtain ⟨g, hg, rfl⟩ := mem_sites.mp h
  exact mem_sites.mpr ⟨_, hs.2 g hg, inv_smul_smul g x⟩

theorem sites_self (hs : FOne.SymmMoves T) (x : X) : x ∈ sites T x :=
  mem_sites.mpr ⟨1, hs.1, one_smul _ _⟩

theorem overlap (hs : FOne.SymmMoves T) (hx : x ∈ sites T v) (hy : y ∈ sites T v) :
    FOne.Adj (T * T) x y := by
  obtain ⟨g, hg, h⟩ := mem_sites.mp (sites_rev hs hx)
  obtain ⟨s, hs', h'⟩ := mem_sites.mp hy
  exact ⟨s*g, mem_mul.mpr ⟨s, hs', g, hg, rfl⟩, by rw [mul_smul, h, h']⟩

theorem overlap_symm (hs : FOne.SymmMoves T) (x y : X) (h : FOne.Adj (T * T) x y) :
    FOne.Adj (T * T) y x := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  exact ⟨_, mem_mul.mpr ⟨_, hs.2 b hb, _, hs.2 a ha, (mul_inv_rev a b).symm⟩,
    inv_smul_smul (a*b) x⟩

theorem sites_family {Y : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G)
    {a : Y → X} (ha : Measurable a) :
    Family Measurable (fun y => sites S (a y)) :=
  Family.fixedImage S (fun g y => g • a y) fun g => (hm g).comp ha

variable [MeasurableSpace X]

structure Charts (T : Finset G) (X : Type*) [MulAction G X] [MeasurableSpace X]
    (n d : ℕ) where
  F : Finset G
  z : X → Fin n → X
  c : X → Fin d
  pos : 0 < n
  symm : FOne.SymmMoves T
  moves : ∀ g : G, Measurable (fun x : X => g • x)
  centers : ∀ i, Measurable (fun x => z x i)
  coloring : Measurable c
  disp : ∀ x i, FOne.Adj F x (z x i)
  dense : ∀ x, (T.card : ℝ) * (∑ i, FOne.ind (∃ y, FOne.Adj T x y ∧ z x i ≠ z y i)) ≤ n
  sep : ∀ x, ∀ u ∈ sites (T ∪ F⁻¹) x, ∀ v ∈ sites (T ∪ F⁻¹) x, c u = c v → u = v

theorem charts_exist [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : FOne.Centers G X)
    (hs : FOne.SymmMoves T) : ∃ n d, Nonempty (Charts T X n d) := by
  obtain ⟨n, hn, F, z, hmz, hF, hdense⟩ := FOne.denseCenters hm ha T hs T.card
  obtain ⟨d, c, hc, hsep⟩ := FOne.Menu.ball_coloring hm (T ∪ F⁻¹)
  refine ⟨n, d, ⟨⟨F, z, c, hn, hs, hm, hmz, hc, hF, hdense, ?_⟩⟩⟩
  intro x u hu v hv
  obtain ⟨g, hg, rfl⟩ := mem_sites.mp hu
  obtain ⟨g', hg', rfl⟩ := mem_sites.mp hv
  exact hsep x g hg g' hg'

namespace Charts
variable (C : Charts T X n d)

/-- Variables belonging to chart (i,y). -/
def fiber (i : Fin n) (y : X) : Finset X :=
  (sites C.F⁻¹ y).filter (fun v => C.z v i = y)

/-- Tests meeting that chart. Symmetry identifies the tests using v
with the elements of sites T v. -/
def tests (i : Fin n) (y : X) : Finset X :=
  (C.fiber i y).biUnion (sites T)

/-- Centers of charts with first index i that see the test at x. -/
def seen (x : X) (i : Fin n) : Finset X :=
  (sites T x).image (fun v => C.z v i)

theorem mem_fiber {i : Fin n} : v ∈ C.fiber i y ↔ C.z v i = y := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨g, hg, e⟩ := C.disp v i
  rw [← h, ← e]
  exact mem_sites.mpr ⟨g⁻¹, by simpa using hg, inv_smul_smul g v⟩

theorem mem_tests {i : Fin n} : x ∈ C.tests i y ↔ y ∈ C.seen x i := by
  simp only [tests, seen, mem_biUnion, mem_image, mem_fiber]
  exact ⟨fun ⟨w, he, hw⟩ => ⟨w, sites_rev C.symm hw, he⟩,
    fun ⟨w, hw, he⟩ => ⟨w, he, sites_rev C.symm hw⟩⟩

theorem subset_tests (v : X) (i : Fin n) : sites T v ⊆ C.tests i (C.z v i) :=
  fun _ h => mem_biUnion.mpr ⟨v, C.mem_fiber.mpr rfl, h⟩

theorem center_seen (hv : v ∈ sites T x) (i : Fin n) : C.z v i ∈ C.seen x i :=
  mem_image.mpr ⟨v, hv, rfl⟩

theorem seen_nonempty (x : X) (i : Fin n) : (C.seen x i).Nonempty :=
  ⟨_, C.center_seen (sites_self C.symm x) i⟩

theorem sep_sites {u v : X} (hu : u ∈ sites T x) (hv : v ∈ sites T x) :
    C.c u = C.c v → u = v :=
  C.sep x _ (image_mono (fun g : G => g • x) subset_union_left hu) _ (image_mono (fun g : G => g • x) subset_union_left hv)

theorem sep_fiber {i : Fin n} {u v : X} (hu : u ∈ C.fiber i y) (hv : v ∈ C.fiber i y) :
    C.c u = C.c v → u = v :=
  C.sep y _ (image_mono (fun g : G => g • y) subset_union_right (mem_filter.mp hu).1)
    _ (image_mono (fun g : G => g • y) subset_union_right (mem_filter.mp hv).1)

theorem card_seen (x : X) : ∑ i, (C.seen x i).card ≤ 2*n := by
  have hi (i : Fin n) : ((C.seen x i).card : ℝ) ≤
      1 + (T.card : ℝ) * FOne.ind (∃ y, FOne.Adj T x y ∧ C.z x i ≠ C.z y i) := by
    unfold FOne.ind
    split
    · have h : (C.seen x i).card ≤ T.card := card_image_le.trans card_image_le
      rw [mul_one]
      linarith [show ((C.seen x i).card : ℝ) ≤ T.card by exact_mod_cast h]
    · rename_i h
      have he : C.seen x i ⊆ {C.z x i} := by
        intro y hy
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact mem_singleton.mpr (by_contra fun hne => h ⟨v, mem_sites.mp hv, Ne.symm hne⟩)
      have ho := card_le_card he
      rw [card_singleton] at ho
      simpa using (Nat.cast_le.mpr ho : ((C.seen x i).card : ℝ) ≤ (1 : ℕ))
  have hl := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  have h : (∑ i, ((C.seen x i).card : ℝ)) ≤ 2 * (n : ℝ) := by linarith [C.dense x]
  exact_mod_cast h

end Charts
end Weiss.Local
