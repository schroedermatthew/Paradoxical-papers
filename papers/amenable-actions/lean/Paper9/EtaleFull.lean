import Paper9.CutAtlas
import Mathlib.Topology.IsLocalHomeomorph

/-! §3.2. A topological groupoid with étale source and target.
A full bisection of the two-sheet amplification specifies a
homeomorphism together with a continuous choice of actual arrows. -/

open Set Topology Filter TopologicalSpace
noncomputable section
namespace Paper9.Cut

structure Etale (X D : Type) [TopologicalSpace X] [TopologicalSpace D] where
  src : D → X
  dst : D → X
  unit : X → D
  inv : D → D
  mul : D → D → D
  src_local : IsLocalHomeomorph src
  dst_local : IsLocalHomeomorph dst
  unit_continuous : Continuous unit
  inv_continuous : Continuous inv
  mul_continuous : ContinuousOn (fun p : D × D => mul p.1 p.2) {p | src p.1 = dst p.2}
  src_unit : ∀ x, src (unit x) = x
  dst_unit : ∀ x, dst (unit x) = x
  src_inv : ∀ d, src (inv d) = dst d
  dst_inv : ∀ d, dst (inv d) = src d
  src_mul : ∀ {g h}, src g = dst h → src (mul g h) = src h
  dst_mul : ∀ {g h}, src g = dst h → dst (mul g h) = dst g
  unit_mul : ∀ d, mul (unit (dst d)) d = d
  mul_unit : ∀ d, mul d (unit (src d)) = d
  inv_mul : ∀ d, mul (inv d) d = unit (src d)
  mul_inv : ∀ d, mul d (inv d) = unit (dst d)
  mul_assoc : ∀ {g h k}, src g = dst h → src h = dst k →
    mul (mul g h) k = mul g (mul h k)

namespace Etale

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

structure Full where
  home : (X × Bool) ≃ₜ (X × Bool)
  chart : X × Bool → D
  continuous : Continuous chart
  source : ∀ x, E.src (chart x) = x.1
  target : ∀ x, E.dst (chart x) = (home x).1

def label (x : X × Bool) (g : E.Full) := g.chart x

theorem src_continuous : Continuous E.src := E.src_local.continuous
theorem dst_continuous : Continuous E.dst := E.dst_local.continuous

theorem mul_maps {Y : Type} [TopologicalSpace Y] {a b : Y → D} (ca : Continuous a)
    (cb : Continuous b) (m : ∀ y, E.src (a y) = E.dst (b y)) :
    Continuous (fun y => E.mul (a y) (b y)) :=
  E.mul_continuous.comp_continuous (ca.prodMk cb) m

namespace Full

variable {E}

theorem ext {f g : E.Full} (h : ∀ x, f.home x = g.home x)
    (d : ∀ x, f.chart x = g.chart x) : f = g := by
  cases f
  cases g
  congr
  · exact Homeomorph.ext h
  · exact funext d

instance : One E.Full where
  one := ⟨Homeomorph.refl _,fun x => E.unit x.1,E.unit_continuous.comp continuous_fst,
    fun _ => E.src_unit _,fun _ => E.dst_unit _⟩

instance : Inv E.Full where
  inv g := {
    home := g.home.symm
    chart := fun x => E.inv (g.chart (g.home.symm x))
    continuous := E.inv_continuous.comp (g.continuous.comp g.home.symm.continuous)
    source := fun x => by rw [E.src_inv,g.target,g.home.apply_symm_apply]
    target := fun x => by rw [E.dst_inv,g.source]
  }

theorem pair (g h : E.Full) (x : X × Bool) :
    E.src (g.chart (h.home x)) = E.dst (h.chart x) := by rw [g.source,h.target]

instance : Mul E.Full where
  mul g h := {
    home := h.home.trans g.home
    chart := fun x => E.mul (g.chart (h.home x)) (h.chart x)
    continuous := E.mul_maps (g.continuous.comp h.home.continuous) h.continuous (pair g h)
    source := fun x => by rw [E.src_mul (pair g h x),h.source]
    target := fun x => by rw [E.dst_mul (pair g h x),g.target]; rfl
  }

instance : Group E.Full where
  one_mul g := by
    refine ext (fun _ => rfl) ?_
    intro x
    change E.mul (E.unit (g.home x).1) (g.chart x) = g.chart x
    rw [← g.target,E.unit_mul]
  mul_one g := by
    refine ext (fun _ => rfl) ?_
    intro x
    change E.mul (g.chart x) (E.unit x.1) = g.chart x
    rw [← g.source,E.mul_unit]
  mul_assoc g h k := ext (fun _ => rfl) (fun x =>
    E.mul_assoc (pair g h (k.home x)) (pair h k x))
  inv_mul_cancel g := by
    apply ext (fun x => g.home.symm_apply_apply x)
    intro x
    change E.mul (E.inv (g.chart (g.home.symm (g.home x)))) (g.chart x) = E.unit x.1
    rw [g.home.symm_apply_apply,E.inv_mul,g.source]

end Full

instance : MulAction E.Full (X × Bool) where
  smul g x := g.home x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousConstSMul E.Full (X × Bool) := ⟨fun g => g.home.continuous⟩

theorem label_continuous (g : E.Full) : Continuous (fun x => E.label x g) := g.continuous

theorem source (x : X × Bool) (g : E.Full) : E.src (E.label x g) = x.1 := g.source x

theorem target (x : X × Bool) (g : E.Full) : E.dst (E.label x g) = (g • x).1 := g.target x

theorem label_mul (x : X × Bool) (g h : E.Full) :
    E.label x (g*h) = E.mul (E.label (h • x) g) (E.label x h) := rfl

theorem label_inv (x : X × Bool) (g : E.Full) :
    E.label x g⁻¹ = E.inv (E.label (g⁻¹ • x) g) := rfl

theorem label_one (x : X × Bool) : E.label x 1 = E.unit x.1 := rfl

end Etale
end Paper9.Cut
