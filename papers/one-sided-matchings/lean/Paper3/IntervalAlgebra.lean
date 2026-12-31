import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Paper3.IntervalPartition

/-!
# Paper 3, Appendix B.2: Circle rotations, Boolean operations, and charge on `IntAlg H`

Defines circle rotation `rot`, proves `rot_preimage_Ico`, defines the Boolean operations
`botA`, `topA`, `unionA`, `complA`, `interA`, the rotation pullback `rotPre`, and the
well-defined rotation-invariant finitely additive charge `algCharge` on `IntAlg H`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace MinimalCenter

def rot (α : ℝ) (x : ℝ) : ℝ := Int.fract (x + α)

theorem rot_mem_Ico (α x : ℝ) : rot α x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rot_comp (α β x : ℝ) : rot α (rot β x) = rot (α + β) x := by
  simp only [rot]
  have h2 : Int.fract (x + β) + α = (x + (α + β)) + ((-(⌊x + β⌋) : ℤ) : ℝ) := by
    simp only [Int.fract]; push_cast; ring
  rw [h2, Int.fract_add_intCast]

theorem rot_zero {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : rot 0 x = x := by
  simp only [rot, add_zero]
  exact Int.fract_eq_self.mpr hx

theorem rot_preimage_Ico_eq (α : ℝ) {a b : ℝ} (ha0 : 0 ≤ a) (_hab : a ≤ b) (hb1 : b ≤ 1) :
    Set.Ico (0 : ℝ) 1 ∩ (rot α) ⁻¹' Set.Ico a b =
      if b - α - (⌊a - α⌋ : ℝ) ≤ 1 then
        Set.Ico (a - α - (⌊a - α⌋ : ℝ)) (b - α - (⌊a - α⌋ : ℝ))
      else
        Set.Ico (a - α - (⌊a - α⌋ : ℝ)) 1 ∪ Set.Ico 0 (b - α - (⌊a - α⌋ : ℝ) - 1) := by
  set k : ℤ := ⌊a - α⌋
  set a' : ℝ := a - α - (k : ℝ)
  set b' : ℝ := b - α - (k : ℝ)
  have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le (a - α))
  have ha'1 : a' < 1 := by linarith [Int.lt_floor_add_one (a - α)]
  have hb'2 : b' < 2 := by dsimp [b']; linarith [Int.lt_floor_add_one (a - α)]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, rot]
  constructor
  · rintro ⟨hx01, hfx⟩
    let m : ℤ := ⌊x + α⌋
    have hfx_def : Int.fract (x + α) = x + α - (m : ℝ) := rfl
    rw [hfx_def] at hfx
    have hx_ge : a' + ((k + m : ℤ) : ℝ) ≤ x := by push_cast; dsimp [a']; linarith [hfx.1]
    have hx_lt : x < b' + ((k + m : ℤ) : ℝ) := by push_cast; dsimp [b']; linarith [hfx.2]
    have hkm_le : k + m ≤ 0 := by
      by_contra hgt; push Not at hgt
      have h1' : (1 : ℝ) ≤ ((k + m : ℤ) : ℝ) := by exact_mod_cast hgt
      linarith [hx01.2]
    have hkm_ge : -1 ≤ k + m := by
      by_contra hlt; push Not at hlt
      have h2' : ((k + m : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (show k + m ≤ -2 by omega)
      linarith [hx01.1]
    split_ifs with hb'1
    · have hkm0 : k + m = 0 := by
        by_contra hne
        have hneg : k + m = -1 := by omega
        have : ((k + m : ℤ) : ℝ) = -1 := by exact_mod_cast hneg
        linarith [hx01.1]
      have : ((k + m : ℤ) : ℝ) = 0 := by exact_mod_cast hkm0
      exact ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hkm_le with h0 | hlt
      · have : ((k + m : ℤ) : ℝ) = 0 := by exact_mod_cast h0
        exact Or.inl ⟨by linarith, hx01.2⟩
      · have hneg : k + m = -1 := by omega
        have : ((k + m : ℤ) : ℝ) = -1 := by exact_mod_cast hneg
        exact Or.inr ⟨hx01.1, by linarith⟩
  · intro hx
    split_ifs at hx with hb'1
    · have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨ha'0.trans hx.1, hx.2.trans_le hb'1⟩
      refine ⟨hx01, ?_⟩
      have hfl : ⌊x + α⌋ = -k := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by dsimp [a'] at hx; linarith [hx.1], by dsimp [b'] at hx; linarith [hx.2]⟩
      simp only [Int.fract, hfl]; push_cast
      exact ⟨by dsimp [a'] at hx; linarith [hx.1], by dsimp [b'] at hx; linarith [hx.2]⟩
    · rcases hx with hx1 | hx2
      · have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨ha'0.trans hx1.1, hx1.2⟩
        refine ⟨hx01, ?_⟩
        have hfl : ⌊x + α⌋ = -k := by
          rw [Int.floor_eq_iff]; push_cast
          exact ⟨by dsimp [a'] at hx1; linarith [hx1.1], by linarith [hx1.2, Int.floor_le (a - α)]⟩
        simp only [Int.fract, hfl]; push_cast
        exact ⟨by dsimp [a'] at hx1; linarith [hx1.1], by dsimp [b'] at hb'1; linarith [hx1.2]⟩
      · have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx2.1, by linarith [hx2.2]⟩
        refine ⟨hx01, ?_⟩
        have hfl : ⌊x + α⌋ = -k - 1 := by
          rw [Int.floor_eq_iff]; push_cast
          exact ⟨by dsimp [b'] at hb'1; linarith [hx2.1], by dsimp [b'] at hx2; linarith [hx2.2]⟩
        simp only [Int.fract, hfl]; push_cast
        exact ⟨by linarith [hx2.1, Int.lt_floor_add_one (a - α)], by dsimp [b'] at hx2; linarith [hx2.2]⟩

theorem rot_preimage_Ico {H : AddSubgroup ℝ} (h1 : (1 : ℝ) ∈ H) {α : ℝ} (hα : α ∈ H)
    {a b : ℝ} (haH : a ∈ H) (hbH : b ∈ H) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IsIntAlg H (Set.Ico (0 : ℝ) 1 ∩ (rot α) ⁻¹' Set.Ico a b) := by
  rw [rot_preimage_Ico_eq α ha0 hab hb1]
  set k : ℤ := ⌊a - α⌋
  set a' : ℝ := a - α - (k : ℝ)
  set b' : ℝ := b - α - (k : ℝ)
  have hkH : (k : ℝ) ∈ H := by simpa [zsmul_eq_mul] using H.zsmul_mem h1 k
  have ha'H : a' ∈ H := H.sub_mem (H.sub_mem haH hα) hkH
  have hb'H : b' ∈ H := H.sub_mem (H.sub_mem hbH hα) hkH
  have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le (a - α))
  have ha'1 : a' < 1 := by linarith [Int.lt_floor_add_one (a - α)]
  have hab' : a' ≤ b' := by dsimp [a', b']; linarith
  have hb'2 : b' < 2 := by dsimp [b']; linarith [Int.lt_floor_add_one (a - α)]
  split_ifs with hb'1
  · exact ⟨[(a', b')], fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨ha'H, hb'H, ha'0, hab', hb'1⟩, by ext x; simp⟩
  · exact ⟨[(a', 1), (0, b' - 1)], fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨ha'H, h1, ha'0, ha'1.le, le_rfl⟩
      · exact ⟨H.zero_mem, H.sub_mem hb'H h1, le_rfl, by linarith, by linarith⟩,
      by ext x; simp⟩


def botA (H : AddSubgroup ℝ) : IntAlg H := ⟨∅, [], fun _ h => (List.not_mem_nil h).elim, by simp⟩
def topA {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) : IntAlg H := ⟨Set.Ico 0 1, [(0, 1)], fun p hp => by
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨H.zero_mem, h1H, le_rfl, zero_le_one, le_rfl⟩, by ext x; simp⟩
def unionA {H : AddSubgroup ℝ} (U V : IntAlg H) : IntAlg H :=
  ⟨U.1 ∪ V.1, by
    rcases U.2 with ⟨L₁, hL₁, hU⟩
    rcases V.2 with ⟨L₂, hL₂, hV⟩
    refine ⟨L₁ ++ L₂, fun p hp => ?_, ?_⟩
    · rcases List.mem_append.mp hp with h | h; exact hL₁ p h; exact hL₂ p h
    · rw [hU, hV]; ext x
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_append]
      constructor
      · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
        · exact ⟨p, Or.inl hp, hx⟩
        · exact ⟨p, Or.inr hp, hx⟩
      · rintro ⟨p, hp | hp, hx⟩
        · exact Or.inl ⟨p, hp, hx⟩
        · exact Or.inr ⟨p, hp, hx⟩⟩
def complA {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U : IntAlg H) : IntAlg H :=
  ⟨Set.Ico (0 : ℝ) 1 \ U.1, by
    rw [isIntAlg_iff_exists_partition h1H]
    obtain ⟨P, hPU⟩ := (isIntAlg_iff_exists_partition h1H U.1).mp U.2
    refine ⟨P, Set.sdiff_subset, fun j => ?_⟩
    rcases hPU.2 j with hsub | hdisj
    · right; exact Set.disjoint_left.mpr fun x hx hxc => hxc.2 (hsub hx)
    · left; intro x hx
      exact ⟨P.seg_subset_Ico j hx, Set.disjoint_left.mp hdisj hx⟩⟩
def interA {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U V : IntAlg H) : IntAlg H :=
  complA h1H (unionA (complA h1H U) (complA h1H V))
theorem interA_val {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U V : IntAlg H) : (interA h1H U V).1 = U.1 ∩ V.1 := by
  have hUsub : U.1 ⊆ Set.Ico 0 1 := ((isIntAlg_iff_exists_partition h1H U.1).mp U.2).choose_spec.1
  have hVsub : V.1 ⊆ Set.Ico 0 1 := ((isIntAlg_iff_exists_partition h1H V.1).mp V.2).choose_spec.1
  ext x
  simp only [interA, complA, unionA, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    exact ⟨by by_contra h; exact hnot (Or.inl ⟨hx, h⟩),
      by by_contra h; exact hnot (Or.inr ⟨hx, h⟩)⟩
  · rintro ⟨hU, hV⟩
    exact ⟨hUsub hU, fun h => h.elim (fun h1 => h1.2 hU) (fun h2 => h2.2 hV)⟩
def algCharge {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ) (U : IntAlg H) : Γ :=
  (Classical.choose ((isIntAlg_iff_exists_partition h1H U.1).mp U.2)).chargeOn π U.1
theorem algCharge_eq {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ)
    (U : IntAlg H) (P : Partition H) (hPU : P.Refines U.1) :
    algCharge h1H π U = P.chargeOn π U.1 :=
  Partition.chargeOn_eq π h1H
    (Classical.choose_spec ((isIntAlg_iff_exists_partition h1H U.1).mp U.2)) hPU
theorem algCharge_Ico {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ)
    {a b : ℝ} (haH : a ∈ H) (hbH : b ∈ H)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hU : IsIntAlg H (Set.Ico a b)) :
    algCharge h1H π ⟨Set.Ico a b, hU⟩ = π ⟨b - a, H.sub_mem hbH haH⟩ := by
  let S : Finset ℝ := {a, b}
  have hSH : ∀ x ∈ S, x ∈ H := fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact haH; exact hbH
  have hSbnd : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact ⟨ha0, hab.trans hb1⟩; exact ⟨ha0.trans hab, hb1⟩
  let P := Partition.ofFinset h1H S hSH hSbnd
  have haP : a ∈ P.pts := Partition.mem_ofFinset_pts (Finset.mem_insert_self a _)
  have hbP : b ∈ P.pts := Partition.mem_ofFinset_pts (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  obtain ⟨ia, hia, hEqA⟩ := List.getElem_of_mem haP
  obtain ⟨ib, hib, hEqB⟩ := List.getElem_of_mem hbP
  have hiab : ia ≤ ib := by
    by_contra hgt; push Not at hgt
    have := (List.pairwise_iff_getElem.mp P.sorted) ib ia hib hia hgt
    linarith
  have hPref : P.Refines (Set.Ico a b) := by
    refine ⟨fun x hx => ⟨ha0.trans hx.1, hx.2.trans_le hb1⟩, fun j => ?_⟩
    by_cases h1' : ia ≤ j.1 ∧ j.1 < ib
    · left; intro x hx
      refine ⟨?_, hx.2.trans_le ?_⟩
      · have := P.getElem_mono_le hia (by have := j.2; omega) h1'.1
        linarith [hx.1, hEqA]
      · have := P.getElem_mono_le (by have := j.2; omega) hib (by omega : j.1 + 1 ≤ ib)
        linarith [hEqB]
    · right; rw [Set.disjoint_left]; intro x hx hxab
      by_cases hjlt : j.1 < ia
      · have := P.getElem_mono_le (by have := j.2; omega) hia (by omega : j.1 + 1 ≤ ia)
        linarith [hx.2, hxab.1, hEqA]
      · have hjge : ib ≤ j.1 := by omega
        have := P.getElem_mono_le hib (by have := j.2; omega) hjge
        linarith [hx.1, hxab.2, hEqB]
  rw [algCharge_eq h1H π ⟨Set.Ico a b, hU⟩ P hPref]
  unfold Partition.chargeOn
  have hiff : ∀ j : Fin (P.pts.length - 1), P.pts[j.1]'(by have := j.2; omega) ∈ Set.Ico a b ↔ ia ≤ j.1 ∧ j.1 < ib := by
    intro j; constructor
    · rintro ⟨h1', h2'⟩
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have := (List.pairwise_iff_getElem.mp P.sorted) j.1 ia (by have := j.2; omega) hia hlt
        linarith [hEqA]
      · by_contra hge; push Not at hge
        have := P.getElem_mono_le hib (by have := j.2; omega) hge
        linarith [hEqB]
    · rintro ⟨h1', h2'⟩
      refine ⟨?_, ?_⟩
      · have := P.getElem_mono_le hia (by have := j.2; omega) h1'
        linarith [hEqA]
      · have := (List.pairwise_iff_getElem.mp P.sorted) j.1 ib (by have := j.2; omega) hib h2'
        linarith [hEqB]
  dsimp only
  trans (∑ j ∈ Finset.univ.filter (fun j : Fin (P.pts.length - 1) => ia ≤ j.1 ∧ j.1 < ib),
      π ⟨(P.pts[j.1 + 1]'(by have := j.2; omega)) - (P.pts[j.1]'(by have := j.2; omega)),
        H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ia ≤ j.1 ∧ j.1 < ib
    · simp [h, (hiff j).mpr h]
    · have hnot : P.pts[j.1]'(by have := j.2; omega) ∉ Set.Ico a b := fun hm => h ((hiff j).mp hm)
      simp [h, hnot]
  · rw [P.sum_seg_eq_sub π hiab hib]
    congr 1; ext; simp [hEqA, hEqB]
theorem algCharge_bot {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ) :
    algCharge h1H π (botA H) = 0 := by
  have h := algCharge_Ico h1H π H.zero_mem H.zero_mem le_rfl le_rfl zero_le_one (by simpa [botA] using (botA H).2)
  have hEq : (⟨Set.Ico (0 : ℝ) 0, by simpa [botA] using (botA H).2⟩ : IntAlg H) = botA H := Subtype.ext (by simp [botA])
  rw [hEq] at h
  have h0 : (⟨(0 : ℝ) - 0, H.sub_mem H.zero_mem H.zero_mem⟩ : H) = 0 := by ext; simp
  rw [h, h0, map_zero]
theorem algCharge_top {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ) :
    algCharge h1H π (topA h1H) = π ⟨1, h1H⟩ := by
  have h := algCharge_Ico h1H π H.zero_mem h1H le_rfl zero_le_one le_rfl (topA h1H).2
  have hEq : (⟨Set.Ico (0 : ℝ) 1, (topA h1H).2⟩ : IntAlg H) = topA h1H := Subtype.ext rfl
  rw [hEq] at h
  have h1' : (⟨(1 : ℝ) - 0, H.sub_mem h1H H.zero_mem⟩ : H) = ⟨1, h1H⟩ := by ext; simp
  rw [h, h1']
theorem algCharge_add {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ)
    (U V : IntAlg H) (hdisj : Disjoint U.1 V.1) :
    algCharge h1H π (unionA U V) = algCharge h1H π U + algCharge h1H π V := by
  obtain ⟨P₁, h1U⟩ := (isIntAlg_iff_exists_partition h1H U.1).mp U.2
  obtain ⟨P₂, h2V⟩ := (isIntAlg_iff_exists_partition h1H V.1).mp V.2
  let S : Finset ℝ := P₁.pts.toFinset ∪ P₂.pts.toFinset
  let Q := Partition.ofFinset h1H S
    (fun x hx => (Finset.mem_union.mp hx).elim (fun h => P₁.mem_H x (List.mem_toFinset.mp h))
      (fun h => P₂.mem_H x (List.mem_toFinset.mp h)))
    (fun x hx => (Finset.mem_union.mp hx).elim (fun h => P₁.mem_Icc_of_mem (List.mem_toFinset.mp h))
      (fun h => P₂.mem_Icc_of_mem (List.mem_toFinset.mp h)))
  have hQU : Q.Refines U.1 := (Partition.chargeOn_eq_of_subset π (Q := Q) (fun x hx =>
    Partition.mem_ofFinset_pts (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))) h1U).1
  have hQV : Q.Refines V.1 := (Partition.chargeOn_eq_of_subset π (Q := Q) (fun x hx =>
    Partition.mem_ofFinset_pts (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))) h2V).1
  have hQUV : Q.Refines (U.1 ∪ V.1) := by
    refine ⟨Set.union_subset hQU.1 hQV.1, fun j => ?_⟩
    rcases hQU.2 j with h1 | h1
    · exact Or.inl (h1.trans Set.subset_union_left)
    · rcases hQV.2 j with h2 | h2
      · exact Or.inl (h2.trans Set.subset_union_right)
      · exact Or.inr (h1.union_right h2)
  rw [algCharge_eq h1H π (unionA U V) Q hQUV, algCharge_eq h1H π U Q hQU, algCharge_eq h1H π V Q hQV]
  unfold Partition.chargeOn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hU : Q.pts[j.1]'(by have := j.2; omega) ∈ U.1
  · have hV : Q.pts[j.1]'(by have := j.2; omega) ∉ V.1 := fun hv => Set.disjoint_left.mp hdisj hU hv
    simp [unionA, hU, hV]
  · by_cases hV : Q.pts[j.1]'(by have := j.2; omega) ∈ V.1 <;> simp [unionA, hU, hV]
def rotPre {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (γ : ℝ) (hγ : γ ∈ H) (U : IntAlg H) : IntAlg H :=
  ⟨Set.Ico 0 1 ∩ (rot γ) ⁻¹' U.1, by
    rcases U.2 with ⟨L, hL, hU⟩
    rw [hU]
    have hEq : Set.Ico 0 1 ∩ (rot γ) ⁻¹' (⋃ p ∈ L, Set.Ico p.1 p.2) =
        ⋃ p ∈ L, (Set.Ico 0 1 ∩ (rot γ) ⁻¹' Set.Ico p.1 p.2) := by ext x; simp
    rw [hEq]
    clear hEq hU U
    induction L with
    | nil => simpa [botA] using (botA H).2
    | cons p rest ih =>
      have hp : IsIntAlg H (Set.Ico 0 1 ∩ (rot γ) ⁻¹' Set.Ico p.1 p.2) :=
        rot_preimage_Ico h1H hγ (hL p (List.mem_cons_self ..)).1
          (hL p (List.mem_cons_self ..)).2.1 (hL p (List.mem_cons_self ..)).2.2.1
          (hL p (List.mem_cons_self ..)).2.2.2.1 (hL p (List.mem_cons_self ..)).2.2.2.2
      have hrest : IsIntAlg H (⋃ q ∈ rest, Set.Ico 0 1 ∩ (rot γ) ⁻¹' Set.Ico q.1 q.2) :=
        ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hu := (unionA ⟨_, hp⟩ ⟨_, hrest⟩).2
      have hEq2 : (⋃ q ∈ p :: rest, Set.Ico 0 1 ∩ (rot γ) ⁻¹' Set.Ico q.1 q.2) =
          (Set.Ico 0 1 ∩ (rot γ) ⁻¹' Set.Ico p.1 p.2) ∪
          (⋃ q ∈ rest, Set.Ico 0 1 ∩ (rot γ) ⁻¹' Set.Ico q.1 q.2) := by ext x; simp
      rwa [hEq2]⟩
theorem rotPre_charge {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ)
    (γ : ℝ) (hγ : γ ∈ H) (U : IntAlg H) :
    algCharge h1H π (rotPre h1H γ hγ U) = algCharge h1H π U := by
  obtain ⟨P, hPU⟩ := (isIntAlg_iff_exists_partition h1H U.1).mp U.2
  have hIco_ch : ∀ {a b : ℝ} (haH : a ∈ H) (hbH : b ∈ H)
      (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1),
      algCharge h1H π (rotPre h1H γ hγ ⟨Set.Ico a b, ⟨[(a, b)], fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨haH, hbH, ha0, hab, hb1⟩,
        by ext x; simp⟩⟩) = π ⟨b - a, H.sub_mem hbH haH⟩ := by
    intro a b haH hbH ha0 hab hb1
    set k : ℤ := ⌊a - γ⌋
    set a' : ℝ := a - γ - (k : ℝ)
    set b' : ℝ := b - γ - (k : ℝ)
    have hkH : (k : ℝ) ∈ H := by simpa [zsmul_eq_mul] using H.zsmul_mem h1H k
    have ha'H : a' ∈ H := H.sub_mem (H.sub_mem haH hγ) hkH
    have hb'H : b' ∈ H := H.sub_mem (H.sub_mem hbH hγ) hkH
    have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le (a - γ))
    have ha'1 : a' < 1 := by linarith [Int.lt_floor_add_one (a - γ)]
    have hab' : a' ≤ b' := by dsimp [a', b']; linarith
    have hb'2 : b' < 2 := by dsimp [b']; linarith [Int.lt_floor_add_one (a - γ)]
    have hIab : IsIntAlg H (Set.Ico a b) := ⟨[(a, b)], fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact ⟨haH, hbH, ha0, hab, hb1⟩, by ext x; simp⟩
    have hset : (rotPre h1H γ hγ ⟨Set.Ico a b, hIab⟩).1 =
        if b' ≤ 1 then Set.Ico a' b' else Set.Ico a' 1 ∪ Set.Ico 0 (b' - 1) :=
      rot_preimage_Ico_eq γ ha0 hab hb1
    by_cases hb'1 : b' ≤ 1
    · have hIab' : IsIntAlg H (Set.Ico a' b') := ⟨[(a', b')], fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨ha'H, hb'H, ha'0, hab', hb'1⟩,
        by ext x; simp⟩
      have hEq : rotPre h1H γ hγ ⟨Set.Ico a b, hIab⟩ = ⟨Set.Ico a' b', hIab'⟩ :=
        Subtype.ext (hset.trans (by simp only [hb'1, ↓reduceIte]))
      rw [hEq, algCharge_Ico h1H π ha'H hb'H ha'0 hab' hb'1 hIab']
      congr 1; ext; dsimp [a', b']; ring
    · have hI1 : IsIntAlg H (Set.Ico a' 1) := ⟨[(a', 1)], fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact ⟨ha'H, h1H, ha'0, ha'1.le, le_rfl⟩,
        by ext x; simp⟩
      have hI2 : IsIntAlg H (Set.Ico 0 (b' - 1)) := ⟨[(0, b' - 1)], fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨H.zero_mem, H.sub_mem hb'H h1H, le_rfl, by linarith, by linarith⟩,
        by ext x; simp⟩
      have hEq : rotPre h1H γ hγ ⟨Set.Ico a b, hIab⟩ = unionA ⟨Set.Ico a' 1, hI1⟩ ⟨Set.Ico 0 (b' - 1), hI2⟩ :=
        Subtype.ext (by dsimp [unionA]; exact hset.trans (by simp only [hb'1, ↓reduceIte]))
      have hdisj : Disjoint (Set.Ico a' 1) (Set.Ico 0 (b' - 1)) := by
        rw [Set.disjoint_left]; intro x h1 h2; dsimp [a', b'] at h1 h2; linarith [h1.1, h2.2, ha0, hb1]
      rw [hEq, algCharge_add h1H π _ _ hdisj,
          algCharge_Ico h1H π ha'H h1H ha'0 ha'1.le le_rfl hI1,
          algCharge_Ico h1H π H.zero_mem (H.sub_mem hb'H h1H) le_rfl (by linarith) (by linarith) hI2,
          ← map_add]
      congr 1; ext; simp only [AddSubgroup.coe_add, a', b']; ring
  let S : Finset (Fin (P.pts.length - 1)) :=
    Finset.univ.filter fun j => P.pts[j.1]'(by have := j.2; omega) ∈ U.1
  have hseg_alg : ∀ j : Fin (P.pts.length - 1), IsIntAlg H (P.seg j) := fun j =>
    ⟨[(P.pts[j.1]'(by have := j.2; omega), P.pts[j.1 + 1]'(by have := j.2; omega))], fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨P.mem_H _ (List.getElem_mem _), P.mem_H _ (List.getElem_mem _),
        (P.mem_Icc_of_mem (List.getElem_mem _)).1,
        (P.seg_left_lt_right j).le,
        (P.mem_Icc_of_mem (List.getElem_mem _)).2⟩,
      by ext x; simp [Partition.seg]⟩
  have hsum_add : ∀ (T : Finset (Fin (P.pts.length - 1))) (hT : IsIntAlg H (⋃ j ∈ T, P.seg j)),
      algCharge h1H π (rotPre h1H γ hγ ⟨⋃ j ∈ T, P.seg j, hT⟩) =
        ∑ j ∈ T, π ⟨(P.pts[j.1 + 1]'(by have := j.2; omega)) - (P.pts[j.1]'(by have := j.2; omega)),
          H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro hT
      have hEq : rotPre h1H γ hγ ⟨⋃ j ∈ (∅ : Finset _), P.seg j, hT⟩ = botA H :=
        Subtype.ext (by ext x; simp [rotPre, botA])
      rw [hEq, algCharge_bot h1H π, Finset.sum_empty]
    | insert a T ha ih =>
      intro hT
      have hrest : IsIntAlg H (⋃ j ∈ T, P.seg j) := by
        rw [isIntAlg_iff_exists_partition h1H]
        refine ⟨P, fun x hx => ?_, fun j => ?_⟩
        · simp only [Set.mem_iUnion] at hx
          rcases hx with ⟨k, _, hxk⟩
          exact P.seg_subset_Ico k hxk
        · by_cases hjT : j ∈ T
          · left; intro x hx; exact Set.mem_biUnion hjT hx
          · right; rw [Set.disjoint_left]; intro x hxj hxT
            simp only [Set.mem_iUnion] at hxT
            rcases hxT with ⟨k, hkT, hxk⟩
            have hjk : j = k := (P.existsUnique_seg (P.seg_subset_Ico k hxk)).unique hxj hxk
            exact hjT (hjk ▸ hkT)
      have hdisj : Disjoint (rotPre h1H γ hγ ⟨P.seg a, hseg_alg a⟩).1
          (rotPre h1H γ hγ ⟨⋃ j ∈ T, P.seg j, hrest⟩).1 := by
        rw [Set.disjoint_left]; intro x h1 h2
        have hrot1 : rot γ x ∈ P.seg a := h1.2
        have hrot2 : rot γ x ∈ ⋃ j ∈ T, P.seg j := h2.2
        simp only [Set.mem_iUnion] at hrot2
        rcases hrot2 with ⟨k, hkT, hrotk⟩
        have hak : a = k := (P.existsUnique_seg (rot_mem_Ico γ x)).unique hrot1 hrotk
        exact ha (hak ▸ hkT)
      have hEq : rotPre h1H γ hγ ⟨⋃ j ∈ insert a T, P.seg j, hT⟩ =
          unionA (rotPre h1H γ hγ ⟨P.seg a, hseg_alg a⟩) (rotPre h1H γ hγ ⟨⋃ j ∈ T, P.seg j, hrest⟩) :=
        Subtype.ext (by ext x; simp [rotPre, unionA]; tauto)
      rw [hEq, algCharge_add h1H π _ _ hdisj, ih hrest, Finset.sum_insert ha]
      congr 1
      exact hIco_ch (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))
        (P.mem_Icc_of_mem (List.getElem_mem _)).1 (P.seg_left_lt_right a).le
        (P.mem_Icc_of_mem (List.getElem_mem _)).2
  have hUeq : U.1 = ⋃ j ∈ S, P.seg j := by
    ext x
    simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxU
      obtain ⟨j, hj, _⟩ := P.existsUnique_seg (hPU.1 hxU)
      refine ⟨j, ?_, hj⟩
      rcases hPU.2 j with hsub | hdisj
      · exact hsub ⟨le_rfl, P.seg_left_lt_right j⟩
      · exact (Set.disjoint_left.mp hdisj hj hxU).elim
    · rintro ⟨j, hjU, hxj⟩
      rcases hPU.2 j with hsub | hdisj
      · exact hsub hxj
      · exact (Set.disjoint_left.mp hdisj ⟨le_rfl, P.seg_left_lt_right j⟩ hjU).elim
  have hEqU : U = ⟨⋃ j ∈ S, P.seg j, hUeq ▸ U.2⟩ := Subtype.ext hUeq
  rw [algCharge_eq h1H π U P hPU, hEqU, hsum_add S (hUeq ▸ U.2)]
  unfold Partition.chargeOn
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hUeq]; simp [S]) fun _ _ => rfl

end MinimalCenter
end Paper3
