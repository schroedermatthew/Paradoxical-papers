import Mathlib.Topology.Connected.Separation
import Paper5.GroveSingle
import Paper5.GroveExist

/-! # Continuity and transport of the descended coefficient

Rather than make a continuous global choice of the auxiliary paths,
use the compact space of all choices. Its fibers have constant sums.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v p q i j : V Γ L} {z w : F.Stopped}
local notation "W" => V Γ L

theorem whole_at (F : Family Γ X L) (x : X) : ∃ z : F.Whole, z.val.val.1 = x := by
  obtain ⟨a,h,e⟩ := F.rooted x none
  exact ⟨⟨⟨(x,a),h⟩,fun v hv => ((e v).mp hv.2).elim (by simp) (fun h => h hv.1)⟩,rfl⟩

def oneStop (F : Family Γ X L) (x : X) (p : W) : F.Stopped :=
  ⟨(x,(F.rooted x (some p)).choose),(F.rooted x (some p)).choose_spec.1⟩

def sectionAt (F : Family Γ X L) (p : W) : Set F.Stopped :=
  {z | z.val.2 p = none ∧ F.stops z ⊆ {p}}

theorem section_closed (F : Family Γ X L) (p : W) : IsClosed (F.sectionAt p) := by
  have h : IsClosed {z : F.Stopped | F.stops z ⊆ {p}} := by
    have he : {z : F.Stopped | F.stops z ⊆ {p}} = ⋂ v, {z | v ∈ F.stops z → v = p} := by
      ext z
      simp [Set.subset_def]
    rw [he]
    apply isClosed_iInter
    intro v
    by_cases h : v = p
    · simp [h]
    simp only [h,imp_false]
    exact (F.stop_clopen v).isOpen.isClosed_compl
  exact (F.stepTest (p,none)).isClopen.isClosed.inter h

theorem one_section (F : Family Γ X L) (x : X) (p : W) :
    F.oneStop x p ∈ F.sectionAt p := by
  have h := (F.rooted x (some p)).choose_spec.2
  exact ⟨(h p).mpr (.inl rfl),fun v hv => Option.some.inj (((h v).mp hv.2).resolve_right (fun e => e hv.1))⟩

theorem one_stops (hp : F.active x p) : F.stops (F.oneStop x p) = {p} := by
  have h := F.one_section x p
  exact Set.Subset.antisymm h.2 (Set.singleton_subset_iff.mpr ⟨hp,h.1⟩)

open Paper5.Fixed
namespace PathDefect
variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]
  {c : C(X,ℤ)} (B : F.PathDefect c)
variable [Fintype L]

omit [Fintype L] [CompactSpace X] [TotallySeparatedSpace X] in
theorem empty_total (h : F.stops z ⊆ ∅) : total Γ B.f z = 0 := by
  have he (g : Γ) : B.f (g • z) = 0 := by
    by_contra hn
    obtain ⟨v,_,hv⟩ := B.supp _ hn
    exact h ((F.stop_iff _ _ _).mp hv)
  simp [total,he]

def coefficient (p : W) (x : X) : ℤ := total Γ B.f (F.oneStop x p)

theorem coefficient_eq (hz : F.stops z = {p}) :
    total Γ B.f z = B.coefficient p z.val.1 := by
  have h : p ∈ F.stops z := by simp [hz]
  exact B.independent rfl hz (one_stops h.1)

theorem coefficient_section (hz : z ∈ F.sectionAt p) :
    B.coef p z = B.coefficient p z.val.1 := by
  rw [B.coef_eq hz.2]
  by_cases hp : F.active z.val.1 p
  · exact B.coefficient_eq (Set.Subset.antisymm hz.2 (Set.singleton_subset_iff.mpr ⟨hp,hz.1⟩))
  have he (w : F.Stopped) (hx : w.val.1 = z.val.1) (hw : w ∈ F.sectionAt p) :
      total Γ B.f w = 0 := by
    apply B.empty_total
    intro v hv
    have h : F.active w.val.1 v := hv.1
    rw [hx,show v = p from hw.2 hv] at h
    exact (hp h).elim
  exact (he z rfl hz).trans (he (F.oneStop z.val.1 p) rfl (F.one_section z.val.1 p)).symm

theorem coefficient_continuous (p : W) : Continuous (B.coefficient p) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  let T := F.sectionAt p ∩ (B.coef p) ⁻¹' s
  have ht : IsClosed T := (F.section_closed p).inter (hs.preimage (B.coef p).continuous)
  have e : B.coefficient p ⁻¹' s = F.stopProj '' T := by
    ext x
    constructor
    · intro h
      have hz := F.one_section x p
      exact ⟨_,⟨hz,show B.coef p (F.oneStop x p) ∈ s by
        rw [B.coefficient_section hz];exact h⟩,rfl⟩
    · rintro ⟨z,⟨h,hz⟩,rfl⟩
      change B.coefficient p z.val.1 ∈ s
      rw [←B.coefficient_section h]
      exact hz
  rw [e]
  exact (ht.isCompact.image F.stopProj.continuous).isClosed

def weight (p : W) : C(X,ℤ) := ⟨B.coefficient p,B.coefficient_continuous p⟩

theorem weight_eq (hz : F.stops z = {p}) : total Γ B.f z = B.weight p z.val.1 :=
  B.coefficient_eq hz

theorem weight_inactive (h : ¬ F.active x p) : B.weight p x = 0 := by
  apply B.empty_total (z:=F.oneStop x p)
  intro v hv
  have e : v = p := (F.one_section x p).2 hv
  subst v
  exact (h hv.1).elim

theorem weight_shift (g : Γ) (x : X) (p : W) :
    B.weight (g • p) (g • x) = B.weight p x := by
  by_cases hp : F.active x p
  · have h := one_stops hp
    exact (B.weight_eq (shift_stops g h)).symm.trans
      ((total_shift B.f g (F.oneStop x p)).trans (B.weight_eq h))
  rw [B.weight_inactive (mt (F.active_eqv g x p).mp hp),B.weight_inactive hp]

theorem weight_adj (hi : F.adj x p i) : B.weight i x = B.weight p x := by
  have h : F.stops (F.oneStop x p) = {p} := one_stops (F.adj_active hi)
  have hp : p ∈ F.stops (F.oneStop x p) := by simp [h]
  have hj : F.adj (F.oneStop x p).val.1 p i := hi
  have he : F.stops (F.slide hp hj) = {i} := by simp [F.slide_stops,h]
  exact (B.weight_eq he).symm.trans ((B.slide_total hp (by simp [h]) hj).symm.trans (B.weight_eq h))

theorem weight_linked (h : F.Linked x p q) : B.weight q x = B.weight p x := by
  induction h with
  | self => rfl
  | edge _ hi ih => exact (B.weight_adj hi).trans ih

end PathDefect
end Paper5.Grove.Family
