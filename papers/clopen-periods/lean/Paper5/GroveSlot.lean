import Paper5.GroveWindowClear

/-!
# Clearing does not enlarge the window of components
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

namespace Clearing

variable (R : Clearing A U D T f) (c : Finset (V Γ ι) → C(X,ℕ)) {g : Γ}

omit [ContinuousConstSMul Γ X] in
theorem proj (g : Γ) (z : Z) :
    A.stopProj (g • R.replace (g⁻¹ • z)) = A.stopProj z := by
  change g • (R.F (g⁻¹ • z)).val.1 = z.val.1
  rw [R.base]
  exact smul_inv_smul _ _

omit [ContinuousConstSMul Γ X] in
theorem translate_visible {v : W} (hv : v ∈ visible A U z.val.1) {s : W}
    (h : A.Linked (g⁻¹ • z).val.1 (g⁻¹ • v) s) :
    g • s ∈ visible A U z.val.1 := by
  obtain ⟨u,hu,he⟩ := hv
  have a : A.Linked (g • g⁻¹ • z.val.1) (g • g⁻¹ • v) (g • s) := h.carry g
  rw [smul_inv_smul,smul_inv_smul] at a
  exact ⟨u,hu,he.trans a⟩

theorem slot_main (hr : Reads U f) (ha : active c T (g⁻¹ • z))
    (hm : Seen U z ⊆ (shift g T : Set W)) : R.slot c g z = f z := by
  rw [slot,pull_apply,cost_apply,ite_eq_left ha]
  apply hr _ _ (R.proj _ _)
  intro v hv
  rw [show (g • R.replace (g⁻¹ • z)).val.1 = z.val.1 from
    congrArg (fun p : X => p) (R.proj g z)] at hv
  change ((R.F (g⁻¹ • z)).val.2 (g⁻¹ • v)).map (g • ·) = z.val.2 v
  rw [R.fixed _ _ ?_]
  · exact congrArg (fun p : A.Stopped => p.val.2 v) (smul_inv_smul g z)
  intro s hs e
  have a := (A.stop_act g (g⁻¹ • z) s).mpr e
  rw [smul_inv_smul] at a
  obtain ⟨t,ht,et⟩ := Finset.mem_image.mp (hm ⟨a,translate_visible (z := z) hv hs⟩)
  exact (MulAction.injective g et) ▸ ht

theorem slot_compare (hr : Reads U f) (hg : g ∈ locations D)
    (he : A.stopProj z = A.stopProj w) (he' : ∀ v ∈ visible A U z.val.1, z.val.2 v = w.val.2 v)
    (h : R.slot c g z ≠ 0) : R.slot c g z = R.slot c g w := by
  obtain ⟨ha,_,hm⟩ := R.slot_info c hg h
  have hx : z.val.1 = w.val.1 := congrArg (fun p : X => p) he
  have hw : active c T (g⁻¹ • w) := by
    constructor
    · intro t ht
      obtain ⟨st,hv⟩ := hm (Finset.mem_image_of_mem _ ht)
      have h' : g • t ∈ A.stops w := by
        refine ⟨?_,(he' _ hv).symm.trans st.2⟩
        rw [←hx]
        exact st.1
      have r := (A.stop_act g⁻¹ w _).mpr h'
      rwa [inv_smul_smul] at r
    · change ∀ t ∈ locations T, c T (g⁻¹ • A.stopProj w) ≤ c (shift t⁻¹ T) (t⁻¹ • g⁻¹ • A.stopProj w)
      rw [← he]
      exact ha.2
  rw [slot,pull_apply,pull_apply,cost_apply,cost_apply,ite_eq_left ha,ite_eq_left hw]
  apply hr _ _ ((R.proj _ _).trans (he.trans (R.proj _ _).symm))
  intro v hv
  rw [show (g • R.replace (g⁻¹ • z)).val.1 = z.val.1 from
    congrArg (fun p : X => p) (R.proj g z)] at hv
  apply congrArg (Option.map (g • ·) : Option W → Option W)
  apply R.reads _ _ _ (congrArg (g⁻¹ • ·) hx)
  intro s hs
  apply congrArg (Option.map (g⁻¹ • ·) : Option W → Option W)
  rw [inv_inv]
  exact he' _ (translate_visible (z := z) hv hs)

theorem slot_reads (hr : Reads U f) (hg : g ∈ locations D) : Reads U (R.slot c g) := by
  intro z w he hv
  by_contra no
  by_cases h : R.slot c g z = 0
  · have h' : R.slot c g w ≠ 0 := fun e => no (h.trans e.symm)
    apply no
    symm
    apply R.slot_compare c hr hg he.symm _ h'
    intro v ev
    rw [← show z.val.1 = w.val.1 from congrArg (fun p : X => p) he] at ev
    exact (hv v ev).symm
  exact no (R.slot_compare c hr hg he hv h)

end Clearing

end Window
end Paper5.Grove.Family
