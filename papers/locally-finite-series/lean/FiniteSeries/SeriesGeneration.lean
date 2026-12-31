import FiniteSeries.CyclicStep
import FiniteSeries.QuotientTests

/-! # §5.1. Finite generation along a subnormal series -/

noncomputable section
namespace FiniteSeries.Rows
open Set Subgroup
open scoped Classical
variable {G : Type} [Group G]

theorem subnormal_small {H : Subgroup G} (s : SeriesStep G H) : Growth.Small H := by
  induction s with
  | start =>
    intro B h
    rw [eq_bot_iff.mpr h]
    infer_instance
  | @extend K H C i p l φ k cond ih =>
    intro B b
    let f := φ.comp (Subgroup.inclusion b)
    apply Growth.extend ih f
    · exact fun x e => (k _).mp e
    rcases cond with fin|cyc
    · infer_instance
    have := Subgroup.isCyclic f.range
    obtain ⟨x,e⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp this
    rw [← e]
    infer_instance

/-- In particular this covers a polycyclic group with one final finite factor. -/
theorem subnormal_fg (s : SeriesStep G ⊤) (B : Subgroup G) : Group.FG B :=
  subnormal_small s B le_top

#print axioms subnormal_fg

end FiniteSeries.Rows
