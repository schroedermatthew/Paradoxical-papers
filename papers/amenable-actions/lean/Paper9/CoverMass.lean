import Paper9.CutAtlas

/-! A finite cover of the support of a Reiter function. Assign each
arrow to its first chart. This avoids multiplicities on overlaps. -/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {Y D T : Type} [TopologicalSpace Y] [TopologicalSpace D] [Fintype T]

structure ChartList (Y D T : Type) [TopologicalSpace Y] [TopologicalSpace D] where
  d : Y → T → D
  ok : Y → T → Prop
  cont : ∀ t, Continuous fun y => d y t
  loc : ∀ t, IsLocallyConstant fun y => ok y t
  eq : ∀ s t, IsLocallyConstant fun y => d y s = d y t

namespace ChartList
variable (L : ChartList Y D T) (w : D → ℝ)
def pick (y : Y) (s : T) :=
  L.ok y s ∧ ∀ t, L.ok y t → L.d y s = L.d y t → Fintype.equivFin T s ≤ Fintype.equivFin T t

theorem pick_lc (s : T) : IsLocallyConstant fun y => L.pick y s := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have u := eventually_all.mpr fun t => (IsLocallyConstant.iff_eventually_eq _).mp (L.loc t) x
  have v := eventually_all.mpr fun t => (IsLocallyConstant.iff_eventually_eq _).mp (L.eq s t) x
  filter_upwards [u,v] with y hu hv
  simp only [pick,hu,hv]

def weight (y : Y) (t : T) : ℝ := if L.pick y t then w (L.d y t) else 0

theorem continuous (hw : Continuous w) (t : T) : Continuous (fun y => L.weight w y t) := by
  rw [continuous_iff_continuousAt]
  intro x
  have e := (IsLocallyConstant.iff_eventually_eq _).mp (L.pick_lc t) x
  by_cases h : L.pick x t
  · apply (hw.comp (L.cont t)).continuousAt.congr_of_eventuallyEq
    filter_upwards [e] with y hy using ite_eq_left (hy.symm ▸ h)
  apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [e] with y hy using ite_eq_right (hy.symm ▸ h)

def live (y : Y) (P : T → Prop) : Finset D :=
  (Finset.univ.filter (fun t => P t ∧ L.pick y t)).image (L.d y)

lemma mem {y : Y} {P : T → Prop} {a : D} :
    a ∈ L.live y P ↔ ∃ t, P t ∧ L.pick y t ∧ L.d y t = a := by
  simp [live,and_assoc]

lemma select {y : Y} {a : D} (h : ∃ t, L.ok y t ∧ L.d y t = a) :
    ∃ t, L.pick y t ∧ L.d y t = a := by
  let S := Finset.univ.filter (fun t => L.ok y t ∧ L.d y t = a)
  obtain ⟨t,h₁,h₂⟩ := h
  obtain ⟨s,hs,sm⟩ := S.exists_min_image (Fintype.equivFin T)
    ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂⟩⟩
  obtain ⟨_,u,v⟩ := Finset.mem_filter.mp hs
  exact ⟨s,⟨u,fun j hj ej => sm j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hj,ej.symm.trans v⟩)⟩,v⟩

theorem total (y : Y) (P : T → Prop) :
    Atlas.wt (L.weight w y) P = ∑ a ∈ L.live y P, w a := by
  have h : Set.InjOn (L.d y) ↑(Finset.univ.filter (fun t => P t ∧ L.pick y t)) := by
    intro s hs t ht e
    have f := (Finset.mem_filter.mp hs).2.2
    have g := (Finset.mem_filter.mp ht).2.2
    exact (Fintype.equivFin T).injective (le_antisymm (f.2 t g.1 e) (g.2 s f.1 e.symm))
  unfold Atlas.wt live
  rw [Finset.sum_image h,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by simp [weight,ite_and]

lemma compare {D' : Type} (f : D' → ℝ) (hf : ∀ d, 0 ≤ f d)
    (S T : Finset D') (h : ∀ d ∈ S, f d ≠ 0 → d ∈ T) :
    ∑ d ∈ S, f d ≤ ∑ d ∈ T, f d := by
  calc
    _ = ∑ d ∈ S ∩ T, f d := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro d hd hn
      exact by_contra fun ne => hn (Finset.mem_inter.mpr ⟨hd,h d hd ne⟩)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun d _ _ => hf d

end ChartList
end Paper9.Cut
