import Paper5.GroveRaise

/-!
# Integral descent for a finite-stop observable

The correction is a sum of differences. Each round increases the
number of stops in the same finite family of components, so only
finitely many rounds are possible.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical TopologicalSpace Filter Topology Set Paper5.Fixed

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {A : Family Γ X ι}
local notation "W" => V Γ ι
local notation "Z" => A.Stopped
namespace Window

variable {U D T : Finset (V Γ ι)} {r : ℕ}
  {z w : A.Stopped} {f : C(A.Stopped,ℤ)}
variable [ContinuousConstSMul Γ X]

variable [CompactSpace X] [TotallySeparatedSpace X]

theorem eliminate (hf : ∀ (g : Γ) (s : X), IsOfFinOrder g → g • s = s → g = 1)
    (U : Finset W) (f : C(Z,ℤ)) (r : ℕ) (hr : 0 < r)
    (read : Reads U f) (hl : Lower U r f) (hz : Vanishes f) :
    f ∈ differences Γ _ := by
  by_cases le : r ≤ U.card
  · obtain ⟨D,hd⟩ := bound hl
    obtain ⟨c,hc⟩ := key hf D
    let R := fun i : ↥(frames D r) =>
      Classical.choice (make hd hz (info i).1 (info i).2)
    let a := correction R c
    have he : a ∈ Exact A := exact_corr R c hr
    have read' : Reads U (f - a) := by
      intro z w hs hv
      rw [sub_apply,sub_apply,read z w hs hv,show a z = a w from read_corr R c read z w hs hv]
    have hz' : Vanishes (f - a) := by
      intro z h
      obtain ⟨ha,ha'⟩ := he.2 z h
      have hb : ∀ w, f w ≠ 0 → ∃ v ∈ D, v ∈ A.stops w := by
        intro w hw
        obtain ⟨T,ht,hs,hT⟩ := hd w hw
        obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
        exact ⟨p,hs hp,(hT hp).1⟩
      have e : total Γ (f - a) z = total Γ f z - total Γ a z :=
        finsum_sub_distrib (support hb h) ha
      rw [e,ha',hz z h,sub_zero]
    have ih := eliminate hf U (f - a) (r+1) (by omega) read' (raise R c hr hd read hc) hz'
    exact (sub_add_cancel f a) ▸ (differences Γ _).add_mem ih he.1
  · have he : f = 0 := by
      ext z
      by_contra h
      obtain ⟨T,ht,hT⟩ := hl z h
      exact le (ht ▸ width hT)
    rw [he]
    exact (differences Γ _).zero_mem
termination_by U.card + 1 - r

theorem from_zero_totals (hf : ∀ (g : Γ) (s : X), IsOfFinOrder g → g • s = s → g = 1)
    (f : C(Z,ℤ)) (h : ∀ z, (∀ v, v ∉ A.stops z) → f z = 0)
    (hz : Vanishes f) : f ∈ differences Γ _ := by
  obtain ⟨U,hu⟩ := A.controls f
  have hc := ((isOpen_discrete ({0} : Set ℤ)).preimage f.continuous).isClosed_compl
  obtain ⟨D,hD⟩ := hc.isCompact.elim_finite_subcover
    (fun v => {z : Z | v ∈ A.stops z})
    (fun v => (A.stop_clopen v).isOpen)
    (fun z hz => Set.mem_iUnion.mpr (by
      by_contra! no
      exact hz (h z no)))
  refine eliminate hf (U ∪ D) f 1 one_pos ?_ ?_ hz
  · intro z w hs hv
    exact hu z w hs fun v h => hv _ ⟨v,Finset.mem_union_left _ h,Linked.refl _ _ _⟩
  · intro z e
    obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (hD e)
    refine ⟨{p},Finset.card_singleton _,fun v h => ?_⟩
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨he,v,Finset.mem_union_right _ hp,Linked.refl _ _ _⟩

end Window
end Paper5.Grove.Family
