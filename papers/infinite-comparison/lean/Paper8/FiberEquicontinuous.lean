import Paper8.FiberReduction
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! §8.1, Theorem B(3). Use equicontinuity on the fiber to get a
finite cover independent of the chosen moves. Separate the resulting
finite family of projected destinations by open neighborhoods. -/

open Set
namespace Paper8
variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] {ρ : X → Y} {y : Y}

/-- The last hypothesis of Theorem B. -/
def EquicontinuousFiber (G : Type) [Group G] [MulAction G X] [MulAction G Y]
    (ρ : X → Y) (y : Y) : Prop :=
  ∀ D : Finset G, ∃ t : ℕ → G, Fiber.Apart D y t ∧
    Equicontinuous (fun i (x : ↥(ρ ⁻¹' ({y} : Set Y))) => t i • x.val)

namespace Fiber

variable [ContinuousConstSMul G X]

theorem equicontinuous_cover (hc : Continuous ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    {V : Set X} (hv : IsOpen V) (D : Finset G) (hd : ReturnCover D V)
    (t : ℕ → G) (ht : Apart D y t)
    (heq : Equicontinuous (fun i (x : ↥(ρ ⁻¹' ({y} : Set Y))) => t i • x.val)) :
    ComparesOn G (ρ ⁻¹' {y}) V := by
  classical
  let P := ρ ⁻¹' ({y} : Set Y)
  let A (d : D) := (fun x : X => d.val • x) ⁻¹' V
  have op (d : D) : IsOpen (A d) := hv.preimage (continuous_const_smul _)
  have cov : univ ⊆ ⋃ d, A d := by
    intro x _
    obtain ⟨d,hm,hi⟩ := hd x
    exact mem_iUnion.mpr ⟨⟨d,hm⟩,hi⟩
  obtain ⟨ε,hε,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov
  choose δ pos vary using fun x : P => (Metric.equicontinuousAt_iff.mp (heq x)) ε hε

  let B (x : P) := Metric.ball x.val (δ x)
  have hcov : P ⊆ ⋃ x, B x := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,Metric.mem_ball_self (pos _)⟩
  have hp : IsCompact P := (isClosed_singleton.preimage hc).isCompact
  obtain ⟨F,hf⟩ := hp.elim_finite_subcover B (fun _ => Metric.isOpen_ball) hcov
  let idx (a : F) := (Fintype.equivFin F a).val
  choose d hball using fun a : F => ball (t (idx a) • a.val.val) (mem_univ _)
  let g (a : F) := (d a).val * t (idx a)
  let z (a : F) := g a • y
  have inj : Function.Injective z := by
    intro a b eq
    simp only [z,g,mul_smul] at eq
    exact (Fintype.equivFin F).injective (Fin.ext (ht _ _ _ (d a).property _ (d b).property eq))
  obtain ⟨W,hw,dis⟩ := (finite_range z).t2_separation
  let U (a : F) := (fun x => g a • x) ⁻¹' (V ∩ (ρ ⁻¹' W (z a)))
  refine ⟨F,inferInstance,U,g,fun a =>
    (hv.inter ((hw _).2.preimage hc)).preimage (continuous_const_smul _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (hf hx)
    let i : F := ⟨a,ha⟩
    refine ⟨i,?_,?_⟩
    · change ((d i).val * t (idx i)) • x ∈ V
      rw [mul_smul]
      apply hball i
      rw [Metric.mem_ball,dist_comm]
      exact vary a ⟨x,hx⟩ (Metric.mem_ball.mp hx') (idx i)
    · change ρ (g i • x) ∈ W (z i)
      rw [he,show ρ x = y from hx]
      exact (hw _).1
  · exact fun _ _ h => h.1
  · intro i j x w hx hw' eq
    apply inj
    by_contra ne
    have mem : ρ (g i • x) ∈ W (z i) := hx.2
    rw [eq] at mem
    exact Set.disjoint_left.mp (dis (mem_range_self i) (mem_range_self j) ne) mem hw'.2

end Fiber

/-- Theorem B(3). Only the given equicontinuous translates on the
fiber, rather than equicontinuity on the entire space, enter the proof. -/
theorem theoremB_3 [ContinuousConstSMul G X] (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    (equic : EquicontinuousFiber G ρ y) {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    Compares G V := by
  obtain ⟨D,hd⟩ := exists_return_cover ((minimal_iff_hits G X).mp hm) hv hne
  obtain ⟨t,ht,h⟩ := equic D
  exact Fiber.reduce hc he hy (Fiber.equicontinuous_cover hc he hv D hd t ht h)

end Paper8
