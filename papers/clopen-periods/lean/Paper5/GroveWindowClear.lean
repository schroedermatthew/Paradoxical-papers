import Paper5.GroveFrame
import Paper5.GroveClear

/-!
# Local clearing and the translated contribution of a tuple

Use the same clearing map for every summand with a given normalized
tuple. The map need only clear the finite test region. Its action
on one component depends solely on that component and the base.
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

structure Clearing (A : Family Γ X ι) (U D T : Finset W) (f : C(A.Stopped,ℤ)) where
  F : C(A.Stopped,A.Stopped)
  base : ∀ z, (F z).val.1 = z.val.1
  frame : ∀ z : A.Stopped, (T : Set W) ⊆ A.stops z → properFrame U D T f (F z)
  reads : ∀ z w u, z.val.1 = w.val.1 →
    (∀ v, A.Linked z.val.1 u v → z.val.2 v = w.val.2 v) → (F z).val.2 u = (F w).val.2 u
  fixed : ∀ z u, (∀ v, A.Linked z.val.1 u v → v ∈ A.stops z → v ∈ T) →
    (F z).val.2 u = z.val.2 u

theorem make [CompactSpace X]
    (hl : Layer U D r f) (hz : Vanishes f) (ht : T.card = r) (h1 : 1 ∈ locations T) :
    Nonempty (Clearing A U D T f) := by
  obtain ⟨E,hE⟩ := finite_test hl hz ht h1
  obtain ⟨F,hF,h₁,h₂,h₃,h₄⟩ := A.clear_steps T E
  exact ⟨F,hF,fun z h => hE (F z) (h₂ _ h) (h₁ _),h₃,h₄⟩

def active (c : Finset (V Γ ι) → C(X,ℕ)) (T : Finset W) (z : Z) :=
  (T : Set W) ⊆ A.stops z ∧ ∀ t ∈ locations T, c T (A.stopProj z) ≤ c (shift t⁻¹ T) (t⁻¹ • A.stopProj z)

theorem active_clopen (c : Finset (V Γ ι) → C(X,ℕ)) (T : Finset W) :
    IsClopen {z : Z | active c T z} := by
  have e : {z : Z | active c T z} = (⋂ v : T, {z : Z | v.val ∈ A.stops z}) ∩
    ⋂ t : ↥(locations T), {z : Z | c T (A.stopProj z) ≤ c (shift t.val⁻¹ T) (t.val⁻¹ • A.stopProj z)} := by
    ext
    simp [active,Set.subset_def]
  rw [e]
  refine (isClopen_iInter_of_finite fun v : T => marked (A := A) v.val).inter
    (isClopen_iInter_of_finite fun t => ?_)
  exact (isClopen_discrete {p : ℕ × ℕ | p.1 ≤ p.2}).preimage
    (((c T).continuous.comp A.stopProj.continuous).prodMk ((c (shift t.val⁻¹ T)).continuous.comp
      ((continuous_const_smul t.val⁻¹).comp A.stopProj.continuous)))

namespace Clearing

variable (R : Clearing A U D T f) (c : Finset (V Γ ι) → C(X,ℕ))

def replace : C(Z,Z) := R.F

def cost (p : Γ) : C(Z,ℤ) := ⟨_,(active_clopen c T).continuous_indicator
  ((pull p f).continuous.comp R.replace.continuous)⟩

theorem cost_apply (p : Γ) (z : Z) :
    R.cost c p z = if active c T z then f (p • R.replace z) else 0 := by
  by_cases h : active c T z
  · exact (Set.indicator_of_mem (s := {z : Z | active c T z}) h
      (fun w => f (p • R.replace w))).trans (ite_eq_left h).symm
  · exact (Set.indicator_of_notMem (s := {z : Z | active c T z}) h
      (fun w => f (p • R.replace w))).trans (ite_eq_right h).symm

def slot (p : Γ) := pull p⁻¹ (R.cost c p)

theorem cost_sum : ∑ p ∈ locations D, R.cost c p = 0 := by
  ext z
  rw [sum_apply,zero_apply]
  by_cases h : active c T z
  · simp only [cost_apply,ite_eq_left h]
    exact (R.frame z h.1).1
  simp [cost_apply,h]

theorem slot_info {p : Γ} (hp : p ∈ locations D) (h : R.slot c p z ≠ 0) :
    active c T (p⁻¹ • z) ∧ shift p T ⊆ D ∧ (shift p T : Set W) ⊆ Seen U z := by
  rw [slot,pull_apply,cost_apply] at h
  have ha : active c T (p⁻¹ • z) := by_contra fun hn => h (ite_eq_right hn)
  rw [ite_eq_left ha] at h
  obtain ⟨hd,hv⟩ := (R.frame (p⁻¹ • z) ha.1).2 p hp h
  refine ⟨ha,hd,fun v he => ?_⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  have e : (p • R.replace (p⁻¹ • z)).val.1 = z.val.1 := by
    change p • (R.F (p⁻¹ • z)).val.1 = z.val.1
    rw [R.base]
    exact smul_inv_smul _ _
  have vis : p • u ∈ visible A U (p • R.replace (p⁻¹ • z)).val.1 :=
    (hv (Finset.mem_image_of_mem _ hu)).2
  rw [e] at vis
  have H := (A.stop_act p (p⁻¹ • z) u).mpr (ha.1 hu)
  rw [smul_inv_smul] at H
  exact ⟨H,vis⟩

end Clearing

end Window
end Paper5.Grove.Family
