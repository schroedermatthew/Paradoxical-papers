import Paper9.CutNearby
import Mathlib.Topology.Separation.Hausdorff

/-! §2.2. A clopen neighborhood carrying the same list of distinct vacant slots. Repeated slots on a single point use the same return motion. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} [ContinuousConstSMul G X]

abbrev Star (G : Type) (n : ℕ) := Fin (n+1) ↪ G × Fin (n+1)

def pt (e : Star G n) (i : Fin (n+1)) (x : X) := (e i).1⁻¹ • x

def Patch (p : Packing G A B (Fin (n+1)) (Fin n)) (e : Star G n) (N : Set X) : Prop :=
  IsClopen N ∧
  (∀ x ∈ N, ∀ i, pt e i x ∈ B ∧ ¬ used p (pt e i x) (e i).2) ∧
  ∀ x ∈ N, ∀ y ∈ N, ∀ i j, pt e i x = pt e j y → (e i).1 = (e j).1

theorem patch [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (ha : IsClopen A) (hb : IsClopen B) (p : Packing G A B (Fin (n+1)) (Fin n))
    {S : Set G} (hp : ∀ i x, Words S 1 (p.step i x).1)
    (x : X) (hx : x ∈ B) : ∃ N ∈ nhds x, ∃ e : Star G n,
      Patch p e N ∧ ∀ i, Words S (2*n) (e i).1 := by
  obtain ⟨D,db,near,⟨v⟩⟩ := nearby_room p hp hx
  choose g bound hg using fun y : D => near _ y.property
  let z (i : Fin (n+1)) := (v i).val.1
  have sep : Function.Injective g := by
    intro y w eq
    apply Subtype.ext
    exact smul_left_cancel (g y) (by rw [hg,eq,hg])
  let e : Star G n :=
    ⟨fun i => (g (z i),(v i).val.2),fun i j eq => v.injective
      (Subtype.ext (Prod.ext (sep (congrArg Prod.fst eq)) (congrArg (fun k : G × Fin (n+1) => k.2) eq)))⟩
  have hit (i) : pt e i x = (z i).val := (inv_smul_eq_iff.mpr (hg _).symm)
  obtain ⟨U,ho,dis⟩ := (finite_range fun i => (z i).val).t2_separation
  let W := {y | ∀ i, pt e i y ∈ B ∧ ¬ used p (pt e i y) (e i).2 ∧ pt e i y ∈ U (z i).val}
  have hw : W ∈ nhds x := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (pt (X := X) e i) := continuous_const_smul _
    have b := db (z i).property
    have h := (ho (z i).val).2.mem_nhds (ho _).1
    have h₁ : B ∈ nhds (pt e i x) := by rw [hit]; exact hb.2.mem_nhds b
    have h₂ : U (z i).val ∈ nhds (pt e i x) := by rw [hit]; exact h
    filter_upwards [c.continuousAt h₁, c.continuousAt h₂,
        ((used_lc ha p).comp_continuous c).eventually_eq x] with y by' uy eq
    refine ⟨by',?_,uy⟩
    change used p (pt e i y) = used p (pt e i x) at eq
    rw [eq,hit]
    exact (v i).property
  obtain ⟨N,hn,mem,sub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hw
  refine ⟨N,hn.2.mem_nhds mem,e,⟨hn,fun y hy i => ⟨(sub hy i).1,(sub hy i).2.1⟩,?_⟩,fun i => bound _⟩
  intro y hy w hw i j eq
  have h : (z i).val = (z j).val := by
    by_contra bad
    exact disjoint_left.mp (dis (mem_range_self i) (mem_range_self j) bad)
      (sub hy i).2.2 (eq.symm ▸ (sub hw j).2.2)
  exact congrArg g (Subtype.ext h)

end Paper9.Cut
