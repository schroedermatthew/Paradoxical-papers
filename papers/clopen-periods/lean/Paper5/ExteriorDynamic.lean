import Paper5.ExteriorSelection

/-!
# The moving family of exterior prescriptions (§13.3)

The selected generators depend locally on the prescribed flow and on
the clopen tests for the endpoints of each positive step.
-/

noncomputable section
namespace Paper5.Exterior
open Classical Finset Filter Topology TopologicalSpace

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : ℕ} {d : Basis G k}

structure Family (d : Basis G k) (X : Type) [TopologicalSpace X] [MulAction G X] where
  data : X → Input d
  cl : ∀ v, IsClopen {x | v ∈ (data x).P}
  cont : Continuous (fun x => (data x).h)
  holes : ∀ (g : G) x v, v ∈ (data (g • x)).P ↔ g⁻¹*v ∈ (data x).P
  flow : ∀ (g : G) x v, (data (g • x)).h v = (data x).h (g⁻¹*v)

namespace Family
variable (F : Family d X)

theorem lc_b (v : G) : IsLocallyConstant (fun x => (F.data x).b v) := by
  apply (IsLocallyConstant.iff_continuous _).mpr
  exact continuous_const.sub (continuous_finsetSum _ fun s _ =>
    (continuous_apply s).comp ((continuous_apply v).comp F.cont))

theorem lc_P (v : G) : IsLocallyConstant (fun x => v ∈ (F.data x).P) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : v ∈ (F.data x).P
  · filter_upwards [(F.cl v).isOpen.mem_nhds h] with y hy
    exact propext ⟨fun _ => h,fun _ => hy⟩
  filter_upwards [(F.cl v).isClosed.isOpen_compl.mem_nhds h] with y hy
  exact propext ⟨fun t => (hy t).elim,fun t => (h t).elim⟩

theorem lc_E (v : G) : IsLocallyConstant (fun x => (F.data x).selected v) := by
  have e : IsLocallyConstant (fun x => (F.data x).eligible v) :=
    (locallyConstant_pi (fun i => F.lc_P (v*d.pos i))).comp
      fun t => univ.filter (fun i => ¬ t i)
  exact (F.lc_P v).comp₂ (e.comp₂ (F.lc_b v) (fun s b => pick s (b.toNat+1)))
    fun t A => if t then ∅ else A

theorem shift_E (g : G) (x : X) (v : G) :
    (F.data (g • x)).selected v = (F.data x).selected (g⁻¹*v) := by
  simp [Input.selected,Input.b,Input.eligible,F.holes,F.flow,mul_assoc,Cayley.divAt]

end Family
end Paper5.Exterior
