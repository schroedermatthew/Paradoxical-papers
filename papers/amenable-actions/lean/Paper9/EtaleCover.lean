import Paper9.EtaleSwap

/-! Every arrow with a prescribed source and target sheet
occurs in a full bisection of the amplification. -/

open Set Topology Filter TopologicalSpace
noncomputable section
namespace Paper9.Cut

namespace Etale
variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

def flip : E.Full := by
  let g (x : X × Bool) := (x.1,!x.2)
  have c : Continuous g :=
    continuous_fst.prodMk ((continuous_of_discreteTopology (f := Bool.not)).comp continuous_snd)
  have i : Function.Involutive g := fun x => by simp [g]
  let t : (X × Bool) ≃ₜ (X × Bool) := ⟨⟨g,g,i,i⟩,c,c⟩
  exact ⟨t,fun x => E.unit x.1,E.unit_continuous.comp continuous_fst,
    fun _ => E.src_unit _,fun _ => E.dst_unit _⟩

theorem label_flip (x : X × Bool) (g : E.Full) :
    E.label x (E.flip * g) = E.label x g := by
  rw [E.label_mul]
  change E.mul (E.unit (g • x).1) (E.label x g) = E.label x g
  rw [← E.target,E.unit_mul]

theorem cover [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] (d : D) (a b : Bool) :
    ∃ g : E.Full, E.label (E.src d,a) g = d ∧ g • (E.src d,a) = (E.dst d,b) := by
  obtain ⟨p,m⟩ := E.patch d
  by_cases ne : a ≠ b
  · obtain ⟨g,h⟩ := p.swap a b ne
    exact ⟨g,h d m⟩
  obtain rfl := not_ne_iff.mp ne
  obtain ⟨g,h⟩ := p.swap a (!a) (by cases a <;> decide)
  obtain ⟨l,t⟩ := h d m
  refine ⟨E.flip * g,(E.label_flip _ g).trans l,?_⟩
  rw [mul_smul,t]
  change (E.dst d,!(!a)) = _
  simp

end Etale
end Paper9.Cut
