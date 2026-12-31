import Paper5.GroveSum

/-! # Raising the number of observed stops without enlarging the window -/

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

variable (R : ∀ i : ↥(frames D r), Clearing A U D i.val f) (c : Finset (V Γ ι) → C(X,ℕ))

theorem raise (hr : 0 < r) (hl : Layer U D r f) (read : Reads U f)
    (hc : ∀ T ⊆ D, ∀ s : X,
      Set.InjOn (fun p : Γ => c (shift p⁻¹ T) (p⁻¹ • s)) (locations T)) :
    Lower U (r+1) (f - correction R c) := by
  intro z hz
  rw [sub_apply,sub_ne_zero] at hz
  have count : ∃ T : Finset W, T.card = r ∧ T ⊆ D ∧ (T : Set W) ⊆ Seen U z := by
    by_cases hf : f z = 0
    · exact count_corr R c (fun h => hz (hf.trans h.symm))
    exact hl z hf
  obtain ⟨L,hlc,hld,hL⟩ := count
  by_contra bad
  have ma : Seen U z ⊆ (L : Set W) := by
    intro v hv
    by_contra h
    refine bad ⟨insert v L,by rw [Finset.card_insert_of_notMem h,hlc],?_⟩
    simpa only [Finset.coe_insert] using Set.insert_subset hv hL
  let g (p : Γ) := c (shift p⁻¹ L) (p⁻¹ • A.stopProj z)
  have hn : (locations L).Nonempty :=
    (Finset.card_pos.mp (hlc.symm ▸ hr : 0 < L.card)).image _
  obtain ⟨p,hp,minimal⟩ := Finset.exists_min_image (locations L) g hn
  have ld : locations L ⊆ locations D := Finset.image_mono _ hld
  let i : ↥(frames D r) := ⟨shift p⁻¹ L,normalize hlc hld hp⟩
  have ha : active c i.val (p⁻¹ • z) := normalized_active c hL minimal
  have hmain : Seen U z ⊆ (shift p i.val : Set W) := by
    intro a h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (ma h),smul_inv_smul _ _⟩
  have single (j : ↥(frames D r)) (q : Γ) (hq : q ∈ locations D)
      (e : (R j).slot c q z ≠ 0) : q = p ∧ j = i := by
    obtain ⟨ha',_,hm⟩ := (R j).slot_info c hq e
    have eq : shift q j.val = L :=
      Finset.eq_of_subset_of_card_le (fun _ h => ma (hm h))
        (by rw [shift_card,(info j).1,hlc])
    have hqL : q ∈ locations L := by
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (info j).2
      rw [←eq]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hv,
        show q * v.pos = q by rw [he,mul_one]⟩
    have hqp : g q ≤ g p := by
      obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hp
      rw [←eq] at hv
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      change q * t.pos = p at e
      rw [←e]
      unfold g
      rw [mul_inv_rev,mul_smul,←eq,undo,shift_mul,inv_mul_cancel_right]
      exact ha'.2 _ (loc ht)
    have eqp : q = p := hc L hld _ hqL hp (le_antisymm hqp (minimal q hqL))
    subst q
    refine ⟨rfl,Subtype.ext ?_⟩
    change j.val = shift p⁻¹ L
    rw [←eq]
    ext t
    constructor
    · intro ht
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ ht,inv_smul_smul _ _⟩
    intro ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [inv_smul_smul]
    exact ha
  apply hz
  rw [correction,sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Clearing.part,sum_apply,Finset.sum_eq_single_of_mem p (ld hp)]
    · exact ((R i).slot_main c read ha hmain).symm
    · exact fun q hq hn => by_contra fun e => hn (single i q hq e).1
  · intro j _ hne
    rw [Clearing.part,sum_apply]
    exact Finset.sum_eq_zero fun q hq => by_contra fun e => hne (single j q hq e).2

end Window
end Paper5.Grove.Family
