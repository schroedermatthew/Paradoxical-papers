import Paper8.FiberPaths
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Data.Fintype.Prod

/-! §8.4. Encode the clopen packing by a locally constant map on
each source. Use the finite set of all possible differences of
motions to test for competing ports. As in Paper 5 §2.3 no test
compares points of the underlying space. -/

open Set
open scoped Classical
noncomputable section
namespace Paper8.Fiber.Selection
variable {H Z I L : Type} [Group H] [TopologicalSpace Z] [MulAction H Z]

structure Packing (H Z I L : Type) [Group H] [TopologicalSpace Z] [MulAction H Z] where
  step : I → Z → H × L
  lc : ∀ i, IsLocallyConstant (step i)
  inj : ∀ i j x y, (step i x).2 = (step j y).2 → (step i x).1 • x = (step j y).1 • y →
    i = j ∧ x = y

abbrev Triple (H Z I L : Type) [Group H] [TopologicalSpace Z] [MulAction H Z] :=
  Packing H Z (I × Port) (L × Bool)

namespace Triple
variable (p : Triple H Z I L)

def data (x : I × Z) (i : Port) := p.step (x.1,i) x.2
def delta (x : I × Z) (i : Port) (y : I × Z) (j : Port) :=
  (p.data y j).1⁻¹ * (p.data x i).1

def pair (g : H) (a b : H × L × Bool) :=
  a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2 ∧ b.1⁻¹ * a.1 = g

def rival (x : I × Z) (i : Port) (y : I × Z) (j : Port) :=
  (p.data x i).2.1 = (p.data y j).2.1 ∧ (p.data x i).2.2 ≠ (p.data y j).2.2 ∧
    (p.data x i).1 • x.2 = (p.data y j).1 • y.2

lemma send {x i y j} (h : p.rival x i y j) : p.delta x i y j • x.2 = y.2 := by
  rw [delta,mul_smul,h.2.2,inv_smul_smul]

lemma of_pair {x y : I × Z} {i j g} (h : pair g (p.data x i) (p.data y j))
    (e : g • x.2 = y.2) : p.rival x i y j := by
  rw [← h.2.2, mul_smul] at e
  exact ⟨h.1,h.2.1,(inv_smul_eq_iff.mp e)⟩

lemma one_rival {x i y j z k} (a : p.rival x i y j) (b : p.rival x i z k) :
    y = z ∧ j = k := by
  have c : (p.data y j).2.2 = (p.data z k).2.2 := by
    have ha := a.2.1
    have hb := b.2.1
    cases hx : (p.data x i).2.2 <;>
      cases hy : (p.data y j).2.2 <;> cases hz : (p.data z k).2.2 <;> simp_all
  have h := p.inj (y.1,j) (z.1,k) y.2 z.2 (Prod.ext (a.1.symm.trans b.1) c)
    (a.2.2.symm.trans b.2.2)
  exact ⟨Prod.ext (congrArg (Prod.fst : I × Port → I) h.1) h.2,congrArg Prod.snd h.1⟩

variable [TopologicalSpace I] [DiscreteTopology I]

lemma fixed (i : Port) : IsLocallyConstant fun x => p.data x i := by
  have c : IsLocallyConstant (Prod.fst : I × Z → I) :=
    (IsLocallyConstant.iff_continuous _).2 continuous_fst
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [c.eventually_eq x,((p.lc (x.1,i)).comp_continuous
    (show Continuous (Prod.snd : I × Z → Z) from continuous_snd)).eventually_eq x] with y h k
  unfold data
  rw [show y.1 = x.1 from h]
  exact k

variable [CompactSpace Z] [Fintype I] [ContinuousConstSMul H Z]

omit [ContinuousConstSMul H Z] in
lemma finite_deltas :
    ∃ F : Finset H, ∀ x i y j, p.delta x i y j ∈ F := by
  let U := ⋃ i, range (fun x => p.data x i)
  have h : U.Finite := finite_iUnion (fun i => (p.fixed i).range_finite)
  let D (q : (H × L × Bool) × (H × L × Bool)) := q.2.1⁻¹ * q.1.1
  refine ⟨((h.prod h).image D).toFinset,fun x i y j => ?_⟩
  rw [Finite.mem_toFinset]
  exact ⟨(p.data x i,p.data y j),
    ⟨mem_iUnion.mpr ⟨i,mem_range_self x⟩,mem_iUnion.mpr ⟨j,mem_range_self y⟩⟩,rfl⟩

def graph : Graph (I × Z) where
  edge := p.rival
  flip := fun a => ⟨a.1.symm,a.2.1.symm,a.2.2.symm⟩
  unique := p.one_rival
  bit x i := (p.data x i).2.2
  opposite := fun a => a.2.1
  bit_lc i := (p.fixed i).comp (fun t => t.2.2)
  across := by
    intro i A ha
    obtain ⟨F,hf⟩ := p.finite_deltas
    let N (u : F × I × Port) (x : I × Z) := (u.2.1,u.1.val • x.2)
    let R (x : I × Z) (u : F × I × Port) :=
      pair u.1.val (p.data x i) (p.data (N u x) u.2.2) ∧ A (N u x) u.2.2
    have eq : (fun x => ∃ y j, p.rival x i y j ∧ A y j) =
        fun x => ∃ u, R x u := by
      funext x
      apply propext
      constructor
      · rintro ⟨y,j,h,k⟩
        let u : F × I × Port := (⟨_,hf x i y j⟩,y.1,j)
        have e : N u x = y := Prod.ext rfl (p.send h)
        refine ⟨u,?_⟩
        unfold R
        rw [e]
        exact ⟨⟨h.1,h.2.1,rfl⟩,k⟩
      · rintro ⟨u,t,a⟩
        exact ⟨N u x,u.2.2,p.of_pair t rfl,a⟩
    rw [eq]
    apply exists_lc R
    intro u
    have hn : Continuous (N u) :=
      continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)
    exact ((p.fixed i).comp₂ ((p.fixed _).comp_continuous hn) (pair u.1.val)).comp₂
      ((ha _).comp_continuous hn) And

end Triple
end Paper8.Fiber.Selection
