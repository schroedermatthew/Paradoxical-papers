import Paper5.GroveLinks

/-!
# Finite windows of moving trees

The test sites need not stay in different components. Connectivity
is open in the base point. The number of stops in the components
they see is bounded by the number of test sites.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical TopologicalSpace Filter Topology Set Paper5.Fixed

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {A : Family Γ X ι}
local notation "W" => V Γ ι
local notation "Z" => A.Stopped
theorem stop_act (A : Family Γ X ι) (g : Γ) (z : A.Stopped) (p : W) :
    g • p ∈ A.stops (g • z) ↔ p ∈ A.stops z := A.stop_smul g z p

namespace Window
variable {U D T : Finset (V Γ ι)} {r : ℕ}
  {z w : A.Stopped} {f : C(A.Stopped,ℤ)}

def visible (A : Family Γ X ι) (U : Finset W) (x : X) : Set W :=
  {v | ∃ u ∈ U, A.Linked x u v}

def Reads (U : Finset W) (f : C(Z,ℤ)) :=
  ∀ z w, A.stopProj z = A.stopProj w →
    (∀ v ∈ visible A U z.val.1, z.val.2 v = w.val.2 v) → f z = f w

def Seen (U : Finset W) (z : Z) := A.stops z ∩ visible A U z.val.1

def Lower (U : Finset W) (r : ℕ) (f : C(Z,ℤ)) :=
  ∀ z, f z ≠ 0 → ∃ T : Finset W, T.card = r ∧ (T : Set W) ⊆ Seen U z

def Layer (U D : Finset W) (r : ℕ) (f : C(Z,ℤ)) :=
  ∀ z, f z ≠ 0 → ∃ T : Finset W, T.card = r ∧ T ⊆ D ∧ (T : Set W) ⊆ Seen U z

theorem width (h : (T : Set W) ⊆ Seen U z) : T.card ≤ U.card := by
  have ex : ∀ t : T, ∃ u : U, A.Linked z.val.1 u t := by
    intro t
    obtain ⟨u,hu,e⟩ := (h t.property).2
    exact ⟨⟨u,hu⟩,e⟩
  choose g hg using ex
  have hi : Function.Injective g := by
    intro a b e
    have ha := hg a
    rw [e] at ha
    exact Subtype.ext ((ha.symm.trans (hg b)).unique (h a.property).1 (h b.property).1)
  simpa using Fintype.card_le_of_injective _ hi

theorem marked (v : W) : IsClopen {z : Z | v ∈ A.stops z} :=
  A.stop_clopen v

theorem seen_open (U T : Finset W) :
    IsOpen {z : Z | (T : Set W) ⊆ Seen U z} := by
  rw [isOpen_iff_mem_nhds]
  intro z h
  change ∀ᶠ w in 𝓝 z, ∀ v ∈ T, v ∈ Seen U w
  apply (eventually_all_finset T).mpr
  intro v hv
  obtain ⟨hm,u,hu,t⟩ := h hv
  have hc : Continuous (fun q : Z => q.val.1) := A.stopProj.continuous
  filter_upwards [(marked v).isOpen.mem_nhds (x := z) hm,
    hc.continuousAt.eventually t.open_at] with w hw ha
  exact ⟨hw,u,hu,ha⟩

variable [CompactSpace X]

theorem bound (h : Lower U r f) : ∃ D, Layer U D r f := by
  let I := {T : Finset W // T.card = r}
  have hc := ((isOpen_discrete ({0} : Set ℤ)).preimage f.continuous).isClosed_compl
  obtain ⟨J,hJ⟩ := hc.isCompact.elim_finite_subcover
    (fun i : I => {z : Z | (i.val : Set W) ⊆ Seen U z})
    (fun i => seen_open U i.val) (fun z hz => by
      obtain ⟨T,ht,e⟩ := h z hz
      exact mem_iUnion.mpr ⟨⟨T,ht⟩,e⟩)
  refine ⟨J.biUnion Subtype.val,fun z hz => ?_⟩
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hJ hz)
  exact ⟨i.val,i.property,fun v hv => Finset.mem_biUnion.mpr ⟨i,hi,hv⟩,he⟩

end Window
end Paper5.Grove.Family
