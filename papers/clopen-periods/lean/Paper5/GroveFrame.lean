import Paper5.GroveVisible
import Paper5.GroveKey

/-!
# Finite tests for a translated tuple of stops

Normalize a tuple by placing one of its sites over the identity.
The sum of its contributions is zero on states with exactly these stops.
Compactness gives a finite set outside which other stops do not affect
this identity or the visibility needed for the correction.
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

omit [ContinuousConstSMul Γ X] in
theorem stops_eq (g : Γ) (he : A.stops z = T) :
    A.stops (g • z) = ↑(shift g T) := by
  ext v
  have h := A.stop_act g z (g⁻¹ • v)
  rw [smul_inv_smul,he] at h
  rw [h,Finset.mem_coe,Finset.mem_coe,shift,Finset.mem_image]
  exact ⟨fun e => ⟨_,e,smul_inv_smul _ _⟩,by rintro ⟨u,hu,rfl⟩;simpa⟩

def properFrame (U D T : Finset W) (f : C(Z,ℤ)) (z : Z) : Prop :=
  (∑ g ∈ locations D, f (g • z)) = 0 ∧
    ∀ g ∈ locations D, f (g • z) ≠ 0 →
      shift g T ⊆ D ∧ (shift g T : Set W) ⊆ Seen U (g • z)

def Vanishes (f : C(Z,ℤ)) :=
  ∀ z, (A.stops z).Finite → total Γ f z = 0

omit [ContinuousConstSMul Γ X] in
theorem proper_of_exact (hl : Layer U D r f) (hz : Vanishes f) (ht : T.card = r)
    (h1 : 1 ∈ locations T) (he : A.stops z = T) : properFrame U D T f z := by
  have help (g : Γ) (hg : f (g • z) ≠ 0) :
      shift g T ⊆ D ∧ (shift g T : Set W) ⊆ Seen U (g • z) := by
    obtain ⟨L,hL,hd,hs⟩ := hl _ hg
    have sub : L ⊆ shift g T := by
      intro a ha
      have hh : a ∈ A.stops (g • z) := (hs ha).1
      rwa [stops_eq (z := z) g he] at hh
    have e := Finset.eq_of_subset_of_card_le sub (by rw [shift_card,ht,hL])
    rw [←e]
    exact ⟨hd,hs⟩
  refine ⟨?_,fun g _ hg => help g hg⟩
  have e := hz z (he ▸ T.finite_toSet : (A.stops z).Finite)
  have supp : Function.support (fun g : Γ => f (g • z)) ⊆ (locations D : Set Γ) := by
    intro g hg
    obtain ⟨v,hv,ep⟩ := Finset.mem_image.mp h1
    have h : g • v ∈ D := (help g hg).1 (Finset.mem_image_of_mem _ hv)
    have e' : (g • v).pos = g := by change g * v.pos = g; rw [ep,mul_one]
    exact e' ▸ loc h
  rwa [total,finsum_eq_sum_of_support_subset _ supp] at e

theorem proper_open (U D T : Finset W) (f : C(Z,ℤ)) :
    IsOpen {z | properFrame U D T f z} := by
  rw [isOpen_iff_mem_nhds]
  intro z h
  have e : ∀ᶠ w in 𝓝 z, ∀ g ∈ locations D, f (g • w) = f (g • z) ∧
      (f (g • z) ≠ 0 → (shift g T : Set W) ⊆ Seen U (g • w)) := by
    apply (eventually_all_finset _).mpr
    intro g hg
    have a : ∀ᶠ w in 𝓝 z, f (g • w) = f (g • z) :=
      ((isOpen_discrete ({f (g • z)} : Set ℤ)).preimage
        (f.continuous.comp (continuous_const_smul g))).mem_nhds (x := z) rfl
    by_cases hn : f (g • z) = 0
    · exact a.mono fun _ he => ⟨he,fun n => (n hn).elim⟩
    have b := ((seen_open U (shift g T)).preimage (continuous_const_smul g)).mem_nhds
      (x := z) (h.2 g hg hn).2
    filter_upwards [a,b] with w hw bw
    exact ⟨hw,fun _ => bw⟩
  filter_upwards [e] with w hw
  refine ⟨(Finset.sum_congr rfl fun g hg => (hw g hg).1).trans h.1,fun g hg hn => ?_⟩
  rw [(hw g hg).1] at hn
  exact ⟨(h.2 g hg hn).1,(hw g hg).2 hn⟩

variable [CompactSpace X]

theorem finite_test (hl : Layer U D r f) (hz : Vanishes f) (ht : T.card = r)
    (h1 : 1 ∈ locations T) :
    ∃ E : Finset W, ∀ z : Z, (T : Set W) ⊆ A.stops z →
      A.stops z ∩ E ⊆ T → properFrame U D T f z := by
  have hc : IsClosed {z : Z | (T : Set W) ⊆ A.stops z} := by
    have e : {z : Z | (T : Set W) ⊆ A.stops z} =
        ⋂ v : T, {z : Z | v.val ∈ A.stops z} := by ext; simp [Set.subset_def]
    rw [e]
    exact isClosed_iInter fun v => (marked _).isClosed
  have bad := (hc.inter (proper_open U D T f).isClosed_compl).isCompact
  obtain ⟨F,hF⟩ := bad.elim_finite_subcover
    (fun i : {i // i ∉ T} => {z : Z | i.val ∈ A.stops z})
    (fun i => (marked i.val).isOpen) (fun z he => by
      by_contra no
      exact he.2 (proper_of_exact hl hz ht h1 (Subset.antisymm
        (fun v hv => by_contra fun hn => no (mem_iUnion.mpr ⟨⟨v,hn⟩,hv⟩)) he.1)))
  refine ⟨F.image Subtype.val, fun z he hs => by_contra fun no => ?_⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hF ⟨he,no⟩)
  exact i.property (hs ⟨h,Finset.mem_image_of_mem _ hi⟩)

end Window
end Paper5.Grove.Family
