import OccasionalBounds.Sample

/-! # §5. Right translations, positive lower limits and the countable Borel cover -/

open Set Filter
open scoped Classical
noncomputable section
namespace OccasionalBounds
variable {G X : Type} [Group G] [MulAction G X] {μ : ℕ → Sample G}

namespace RightReiter
variable (h : RightReiter μ)
include h

/-- One estimate controls every cell on the entire action, including those
whose maximizing address changes with the point. -/
theorem transport (K : Setoid X) (g : G) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x z : X,
      (μ j).cell K (g • x) z - (μ j).cell K x z < ε := by
  filter_upwards [h g ε e] with j hj x z
  have a := lt_of_abs_lt (hj fun t => K.r z (t • x))
  simpa only [Sample.cell,mul_smul] using a

theorem liminf_le (K : Setoid X) (g : G) (x : X) :
    liminf (fun j => (μ j).peak K (g • x)) atTop ≤
      liminf (fun j => (μ j).peak K x) atTop := by
  by_contra! bad
  obtain ⟨a,lo,ha⟩ := exists_between bad
  apply lo.not_ge
  obtain ⟨b,ab,hb⟩ := exists_between ha
  have ev := eventually_lt_of_lt_liminf hb
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun j => ((μ j).bounds K _ _).1))
  refine le_liminf_of_le (u := fun j => (μ j).peak K x) (isCoboundedUnder_ge_of_eventually_le atTop
    (Eventually.of_forall fun j => ((μ j).bounds K _ _).2)) ?_
  filter_upwards [ev,h.transport K g (sub_pos.mpr ab)] with j hj he
  have diff := he x ((μ j).pick K (g • x))
  have best := (μ j).maximal K x ((μ j).pick K (g • x))
  unfold Sample.peak at hj best ⊢
  linarith

theorem orbit_liminf (K : Setoid X) (g : G) (x : X) :
    liminf (fun j => (μ j).peak K (g • x)) atTop =
      liminf (fun j => (μ j).peak K x) atTop :=
  le_antisymm (h.liminf_le K g x) (by simpa using h.liminf_le K g⁻¹ (g • x))

end RightReiter

/-- (5) needs only one base point per orbit. -/
def Capture (μ : ℕ → Sample G) (E : Setoid X) (K : ℕ → Setoid X) :=
  ∀ x, ∃ y, E.r x y ∧ ∃ i, 0 < liminf (fun j => (μ j).peak (K i) y) atTop

def piece (μ : ℕ → Sample G) (K : Setoid X) (β : ℝ) (N : ℕ) (x : X) :=
  ∀ j, N ≤ j → β ≤ (μ j).peak K x

theorem measurable_piece [MeasurableSpace X] (act : ∀ g : G, Measurable (fun x : X => g • x))
    {K : Setoid X} (hf : Hyperfinite K) (β : ℝ) (N : ℕ) : Measurable (piece μ K β N) :=
  Measurable.forall fun j => measurable_const.imp
    (measurableSet_le measurable_const ((μ j).measurable_peak act hf)).mem

abbrev PieceIndex := ℕ × {b : ℚ // 0 < (b : ℝ)} × ℕ

theorem cover_pieces {E : Setoid X} (orb : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y)
    {K : ℕ → Setoid X} (h : RightReiter μ) (cap : Capture μ E K) (x : X) :
    ∃ i : PieceIndex, piece μ (K i.1) i.2.1.val i.2.2 x := by
  obtain ⟨y,e,i,pos⟩ := cap x
  obtain ⟨g,rfl⟩ := (orb x y).mp e
  rw [h.orbit_liminf] at pos
  obtain ⟨b,pb,hb⟩ := exists_rat_btwn pos
  obtain ⟨n,hn⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hb
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun j => ((μ j).bounds _ _ _).1)))
  exact ⟨(i,⟨b,pb⟩,n),fun j l => (hn j l).le⟩

end OccasionalBounds
