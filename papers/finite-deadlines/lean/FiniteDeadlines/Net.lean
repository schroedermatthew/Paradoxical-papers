import FiniteDeadlines.Compactness
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.MulAction

/-! §3.1. A coarsely dense part of the group with all finite patterns in Y.
Pull the finite partitions back before extracting their common subsequence. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X]

def Free (G X : Type*) [Group G] [MulAction G X] :=
  ∀ x : X, Function.Injective (fun g : G => g • x)

def Net (B : Balls G) (Y : Set X) :=
  ∃ (k : ℕ) (π : G → G), (∀ g, B.close k g (π g)) ∧
    ∀ F : Finset G, ∃ x : X, ∀ g ∈ F, (π g) • x ∈ Y

/-- Ordinary dimension in §1.2. Only diameter and overlap are required. -/
def Asdim (B : Balls G) (Y : Set X) (d : ℕ) :=
  ∀ r : ℕ, 0 < r → ∃ (R : Setoid Y) (m : ℕ),
    (∀ ⦃x y : Y⦄, R x y → B.close m x.val y.val) ∧
    ∀ x : Y, (cell R '' {y : Y | B.close r x.val y.val}).encard ≤ ↑(d+1)

theorem AsdimB.asdim [MeasurableSpace X] {B : Balls G} {Y : Set X} {d : ℕ}
    (h : AsdimB B Y d) : Asdim B Y d := by
  intro r hr
  obtain ⟨R,m,_,diam,over⟩ := h.2 r hr
  exact ⟨R,m,diam,over⟩

theorem Net.dimension [Countable G] {B : Balls G}
    {Y : Set X} (net : Net B Y) (free : Free G X) {d} (dim : Asdim B Y d) :
    AsdimGroup B d := by
  obtain ⟨k,π,near,hits⟩ := net
  intro r pos
  obtain ⟨R,m,diam,over⟩ := dim (k+r+k) (by omega)
  obtain ⟨x0,h0⟩ := hits {1}
  let y0 : Y := ⟨_,h0 1 (Finset.mem_singleton_self _)⟩
  choose x ok using fun n => hits (B.K n)
  let f (n) (g : G) : Y := if h : g ∈ B.K n then ⟨_,ok n g h⟩ else y0
  have eq (n g) (h : g ∈ B.K n) : (f n g).val = π g • x n := by simp [f,h]
  let P (n) := R.comap (f n)
  have bound (n) (g) (hg : g ∈ B.K n) (h) (hh : h ∈ B.K n)
      (e : P n g h) : B.close (k+m+k) g h := by
    have hd := diam (show R (f n g) (f n h) from e)
    obtain ⟨u,hu,eu⟩ := hd
    rw [eq n g hg,eq n h hh,← mul_smul] at eu
    exact Balls.tri (Balls.tri (near g) (show B.close m (π g) (π h) from
      ⟨u,hu,free _ eu⟩)) (Balls.rev (near h))
  have count (n) (g) (hg : g ∈ B.K n) :
      (cell (P n) '' (B.around r g ∩ (B.K n : Set G))).encard ≤ ↑(d+1) := by
    refine le_trans (overlap_of_labels _ _ (fun h => cell R (f n h)) _ ?_ ?_) (over (f n g))
    · rintro h ⟨hr,hh⟩
      refine ⟨f n h,?_,rfl⟩
      change B.close _ (f n g).val (f n h).val
      rw [eq n g hg,eq n h hh]
      obtain ⟨u,hu,eu⟩ := Balls.tri (Balls.tri (Balls.rev (near g)) hr) (near h)
      exact ⟨u,hu,by rw [← mul_smul,show u*π g = π h from eu]⟩
    exact fun _ _ _ _ e => e.symm.subset (R.refl _)
  obtain ⟨S,b,c⟩ := limit_partition P bound count
  exact ⟨S,_,b,c⟩

variable [TopologicalSpace X]
def MinimalOrbits (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :=
  ∀ x : X, Dense (orbit G x)

theorem open_patch [MeasurableSpace X] [BorelSpace X] {Y : Set X}
    (b : MeasurableSet Y) (big : ¬ IsMeagre Y) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ᶠ x in residual X, x ∈ V → x ∈ Y := by
  obtain ⟨V,o,h⟩ := b.baireMeasurableSet.residualEq_isOpen
  refine ⟨V,o,?_,h.mono fun _ e => e.mpr⟩
  by_contra bad
  apply big
  exact h.mono fun x e hx => bad ⟨x,e.mp hx⟩

variable [ContinuousConstSMul G X] [Countable G]

theorem good_translates {V Y : Set X} (h : ∀ᶠ x in residual X, x ∈ V → x ∈ Y) :
    ∀ᶠ x in residual X, ∀ g : G, g • x ∈ V → g • x ∈ Y :=
  eventually_countable_forall.mpr fun g =>
    (tendsto_residual_of_isOpenMap (continuous_const_smul g) (isOpenMap_smul g)).eventually h

variable [MeasurableSpace X] [BorelSpace X]

theorem minimal_net [CompactSpace X] [T2Space X] (B : Balls G)
    (minimal : MinimalOrbits G X) {Y : Set X} (b : MeasurableSet Y)
    (big : ¬ IsMeagre Y) : Net B Y := by
  obtain ⟨V,o,ne,come⟩ := open_patch b big
  obtain ⟨x,good,_⟩ := (dense_of_mem_residual (good_translates (G := G) come)).exists_mem_open o ne
  let U (g : G) := {y : X | g • y ∈ V}
  have cover : univ ⊆ ⋃ g, U g := by
    intro y _
    obtain ⟨z,⟨g,rfl⟩,hz⟩ := (minimal y).exists_mem_open o ne
    exact mem_iUnion.mpr ⟨g,hz⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U
    (fun g => o.preimage (continuous_const_smul g)) cover
  obtain ⟨k,hk⟩ := B.finite_radius F
  have back (a : G) : ∃ g ∈ F, (g*a) • x ∈ Y := by
    obtain ⟨g,hg⟩ := mem_iUnion.mp (hF (mem_univ (a • x)))
    obtain ⟨m,e⟩ := mem_iUnion.mp hg
    exact ⟨g,m,good _ (by rw [mul_smul]; exact e)⟩
  choose f hf ret using back
  exact ⟨k,fun a => f a*a,fun a => ⟨_,hk (hf a),rfl⟩,fun _ => ⟨x,fun a _ => ret a⟩⟩

theorem lemma3_minimal [CompactSpace X] [T2Space X] {B : Balls G}
    (minimal : MinimalOrbits G X) (free : Free G X) {Y : Set X}
    (b : MeasurableSet Y) (big : ¬ IsMeagre Y) {d} (dim : Asdim B Y d) : AsdimGroup B d :=
  (minimal_net B minimal b big).dimension free dim

end FiniteDeadlines
