import Paper10.Balls
import Paper10.Exceptional

/-!
# Paper 10: comparison of two sets, formula (27) (proof of Proposition 10)

`IsGood.disjoint` is the argument that a good member for `A` does not meet `B` if all its points and their partners are ordinary for
`B`. `common_member` shows that the partner of an ordinary point of `A ∩ B` lies in a member that is common to `A` and `B`, and
`formula27` is the resulting inequality.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {A B K H : Set X} {L : ℕ} {M : X → X} {x y z : X}

theorem mem_goodPart : x ∈ goodPart G L B M ↔ ∃ K, IsGood G L B M K ∧ x ∈ K := Iff.rfl

/-- A good member avoids the set. -/
theorem IsGood.notMem (h : IsGood G L B M K) (hx : x ∈ K) : x ∉ B := (mem_oddComps_iff h.mem.1.1 hx).1

/-- **A good member for `A` does not meet `B`.** Here `y` is the point whose edge leaves `K`, its partner `M y` belongs to `B`, and no
point of `K` and no partner of such a point is exceptional for `B`. -/
theorem IsGood.disjoint (hM : IsMatching G M) (hK : IsGood G L A M K) (hy : y ∈ K) (hyK : M y ∉ K) (hyB : M y ∈ B) (hyB' : y ∉ B)
    (hord : ∀ x ∈ K, x ∉ exceptional G L B M) : Disjoint K B := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hKf : K.Finite := by obtain ⟨-, -, -, h, -⟩ := hK.mem.1.1; exact h
  set S := K ∩ B with hS
  have hSf : S.Finite := hKf.subset inter_subset_left
  have hcrit := hK.mem.2 S inter_subset_left (Set.ne_empty_iff_nonempty.1 hne)
  -- the only edge that leaves `K` starts at `y`
  have hin : ∀ x ∈ K, x ≠ y → M x ∈ K := fun x hx hxy => by_contra fun h => hxy (hK.exit.unique ⟨hx, h⟩ ⟨hy, hyK⟩)
  -- the partners of the points of `S` do not belong to `B`
  have hSB : ∀ x ∈ S, M x ∈ K ∧ M x ∉ B := by
    rintro x ⟨hxK, hxB⟩
    refine ⟨hin x hxK fun h => hyB' (h ▸ hxB), ?_⟩
    have h1 : M x ∈ goodPart G L B M := by_contra fun h => hord x hxK (.inr ⟨hxB, h⟩)
    obtain ⟨H, hH, h2⟩ := h1
    exact hH.notMem h2
  have hKB : ∀ x ∈ K, x ∉ B → ∃ H, IsGood G L B M H ∧ x ∈ H := fun x hxK hxB =>
    mem_goodPart.1 (by_contra fun h => hord x hxK (.inl ⟨hxB, h⟩))
  -- the points of `K \ S` with a partner in `B`
  set W : Set X := {x | x ∈ K ∧ x ∉ B ∧ M x ∈ B} with hW
  have hWf : W.Finite := hKf.subset fun x hx => hx.1
  have h1 : S.ncard + 1 ≤ W.ncard := by
    have h2 : insert y (M '' S) ⊆ W := by
      rintro x (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨hy, hyB', hyB⟩
      · exact ⟨(hSB s hs).1, (hSB s hs).2, by rw [hM.invol]; exact hs.2⟩
    have h3 : y ∉ M '' S := by
      rintro ⟨s, hs, rfl⟩
      rw [hM.invol] at hyK
      exact hyK hs.1
    have h4 := ncard_le_ncard h2 hWf
    rwa [ncard_insert_of_notMem h3 (hSf.image M), ncard_image_of_injective _ hM.injective] at h4
  -- each of them lies in an odd component of `K - S` that contains no other point of `W`
  have hBS : B ⊆ Kᶜ ∪ S := fun x hx => by
    by_cases h : x ∈ K
    exacts [.inr ⟨h, hx⟩, .inl h]
  have hWS : ∀ w ∈ K, w ∉ B → w ∉ Kᶜ ∪ S := by
    rintro w hw hwB (h | h)
    exacts [h hw, hwB h.2]
  have honly : ∀ w ∈ W, ∀ x ∈ comp G (Kᶜ ∪ S) w, M x ∈ B → x = w := by
    intro w hw x hx hxB
    obtain ⟨H, hH, hwH⟩ := hKB w hw.1 hw.2.1
    have h2 : comp G (Kᶜ ∪ S) w ⊆ H := by
      rw [(mem_oddComps_iff hH.mem.1.1 hwH).2]; exact comp_subset_comp hBS w
    exact hH.exit.unique ⟨h2 hx, fun h => hH.notMem h hxB⟩ ⟨hwH, fun h => hH.notMem h hw.2.2⟩
  have hodd : ∀ w ∈ W, comp G (Kᶜ ∪ S) w ∈ oddComps G (Kᶜ ∪ S) := by
    intro w hw
    have hwS := hWS w hw.1 hw.2.1
    have hsub : comp G (Kᶜ ∪ S) w ⊆ K := fun x hx => by_contra fun h => notMem_of_mem_comp hwS hx (.inl h)
    have hf := hKf.subset hsub
    refine ⟨w, hwS, rfl, hf, ?_⟩
    have h2 : Even (comp G (Kᶜ ∪ S) w \ {w}).ncard := by
      refine even_ncard_of_invol (m := M) (hf.subset sdiff_subset) ?_ (fun x hx => hK.covered x (hsub hx.1)) hM.invol
      rintro x ⟨hx, hxw⟩
      have hxB : M x ∉ B := fun h => hxw (honly w hw x hx h)
      have h3 : M x ∈ K := hin x (hsub hx) fun h => hxB (h ▸ hyB)
      refine ⟨(adj_comp hwS hx (hM.adj x (hK.covered x (hsub hx)))).resolve_left (hWS _ h3 hxB), fun h => ?_⟩
      have h4 : M w = x := by rw [← mem_singleton_iff.1 h, hM.invol]
      exact notMem_of_mem_comp hwS hx (hBS (h4 ▸ hw.2.2))
    have h3 := ncard_sdiff_singleton_add_one (mem_comp_self : w ∈ comp G (Kᶜ ∪ S) w) hf
    rw [Nat.even_iff] at h2
    rw [Nat.odd_iff]
    omega
  have h2 : W.ncard ≤ oddCount G K S := by
    refine ncard_le_ncard_of_injOn (fun w => comp G (Kᶜ ∪ S) w) hodd ?_ (finite_oddComps ?_)
    · intro w hw w' hw' h
      have h3 : w' ∈ comp G (Kᶜ ∪ S) w := by
        change comp G (Kᶜ ∪ S) w = comp G (Kᶜ ∪ S) w' at h
        rw [h]; exact mem_comp_self
      exact (honly w hw w' h3 hw'.2.2).symm
    · exact hKf.subset fun x hx => by_contra fun h => hx (.inl h)
  omega

/-- The members of `critComps G L A` that also belong to `critComps G L B` are odd components of `G - (A ∩ B)`. -/
theorem common_subset : {K | K ∈ critComps G L A ∧ K ∈ critComps G L B} ⊆ oddComps G (A ∩ B) := by
  rintro K ⟨hKA, hKB⟩
  obtain ⟨x, hx, hKx, hfin, hodd⟩ := hKA.1.1
  have hxK : x ∈ K := hKx ▸ mem_comp_self
  refine ⟨x, fun h => hx h.1, Subset.antisymm ?_ ?_, hfin, hodd⟩
  · conv_lhs => rw [hKx]
    exact comp_subset_comp inter_subset_left x
  · refine comp_subset_of_closed hxK fun y hy z e hz => ?_
    by_cases h : z ∈ A
    · exact oddComps_closed hKB.1.1 y hy z e fun h' => hz ⟨h, h'⟩
    · exact oddComps_closed hKA.1.1 y hy z e h

/-- **The common member.** If `z` belongs to `A ∩ B` and no exceptional point for `A` or `B` has distance at most `2L` from `z`, then the
partner of `z` lies in a member that is good for `A` and also belongs to `critComps G L B`. -/
theorem common_member (hM : IsMatching G M) (hL : 0 < L) (hzA : z ∈ A) (hzB : z ∈ B)
    (hord : ∀ x ∈ ball G (2 * L) z, x ∉ exceptional G L A M ∧ x ∉ exceptional G L B M) :
    ∃ K, IsGood G L A M K ∧ K ∈ critComps G L B ∧ M z ∈ K := by
  have hself := hord z mem_ball_self
  obtain ⟨K, hK, hyK⟩ := mem_goodPart.1 (by_contra fun h => hself.1 (.inr ⟨hzA, h⟩) : M z ∈ goodPart G L A M)
  obtain ⟨H, hH, hyH⟩ := mem_goodPart.1 (by_contra fun h => hself.2 (.inr ⟨hzB, h⟩) : M z ∈ goodPart G L B M)
  have hzK : z ∉ K := fun h => hK.notMem h hzA
  have hzH : z ∉ H := fun h => hH.notMem h hzB
  have hne : M z ≠ z := fun h => hzK (h ▸ hyK)
  -- the points of the two members are near `z`
  have hnear : ∀ {C N : Set X}, IsGood G L C M N → M z ∈ N → ∀ x ∈ N, x ∈ ball G (2 * L) z := by
    intro C N hN hyN x hx
    obtain ⟨h1, h2⟩ := mem_oddComps_iff hN.mem.1.1 hyN
    have hfin : N.Finite := by obtain ⟨-, -, -, h, -⟩ := hN.mem.1.1; exact h
    have h3 : N ⊆ ball G (L - 1) (M z) := by
      have h4 := comp_subset_ball (G := G) (A := C) (x := M z) (n := L - 1) (h2 ▸ hfin) h1 (by
        rw [← h2]; exact hN.mem.1.2.trans (by omega))
      rwa [← h2] at h4
    exact ball_mono (by omega) (ball_trans (mem_ball_one (hM.adj z hne)) (h3 hx))
  have hKB : Disjoint K B := hK.disjoint hM hyK (by rw [hM.invol]; exact hzK) (by rw [hM.invol]; exact hzB) (hH.notMem hyH)
    fun x hx => (hord x (hnear hK hyK x hx)).2
  have hHA : Disjoint H A := hH.disjoint hM hyH (by rw [hM.invol]; exact hzH) (by rw [hM.invol]; exact hzA) (hK.notMem hyK)
    fun x hx => (hord x (hnear hH hyH x hx)).1
  -- both sets are the component of `M z`
  have h1 := (mem_oddComps_iff hK.mem.1.1 hyK)
  have h2 := (mem_oddComps_iff hH.mem.1.1 hyH)
  have hKH : K = H := by
    refine Subset.antisymm ?_ ?_
    · have h3 : comp G A (M z) ⊆ comp G B (M z) := by
        refine (comp_subset_of_closed (K := K ∩ comp G B (M z)) ⟨hyK, mem_comp_self⟩ fun u hu v e hv => ?_).trans inter_subset_right
        have hvK : v ∈ K := oddComps_closed hK.mem.1.1 u hu.1 v e hv
        exact ⟨hvK, (adj_comp h2.1 hu.2 e).resolve_left (Set.disjoint_left.1 hKB hvK)⟩
      rw [h1.2, h2.2]; exact h3
    · have h3 : comp G B (M z) ⊆ comp G A (M z) := by
        refine (comp_subset_of_closed (K := H ∩ comp G A (M z)) ⟨hyH, mem_comp_self⟩ fun u hu v e hv => ?_).trans inter_subset_right
        have hvH : v ∈ H := oddComps_closed hH.mem.1.1 u hu.1 v e hv
        exact ⟨hvH, (adj_comp h1.1 hu.2 e).resolve_left (Set.disjoint_left.1 hHA hvH)⟩
      rw [h1.2, h2.2]; exact h3
  exact ⟨K, hK, hKH ▸ hH.mem, hyK⟩

section Measurable

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {φ : X → ℝ} [IsProbabilityMeasure μ] {η : ℝ}

/-- **Formula (27), quantitative form.** The product of `μ(A ∩ B)` and `μ(A ∆ B)` is small if the points near the exceptional points form
a small set. -/
theorem formula27 (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hη : 0 ≤ η) (hgap : TutteGap μ G η) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hM : IsMatching G M) (hMm : Measurable M) (hL : 0 < L) :
    η * (μ.real (A ∩ B) * μ.real (symmDiff A B)) ≤ μ.real (nbhd G (2 * L) (exceptional G L A M ∪ exceptional G L B M)) := by
  have hCA := isFam_critComps (L := L) hG hφ hφm hA
  have hCB := isFam_critComps (L := L) hG hφ hφm hB
  set Z := nbhd G (2 * L) (exceptional G L A M ∪ exceptional G L B M) with hZ
  have hZm : MeasurableSet Z :=
    measurableSet_nbhd hG ((measurableSet_exceptional hCA hA hMm).union (measurableSet_exceptional hCB hB hMm))
  -- the common members
  set 𝒦 : Set (Set X) := {K | K ∈ critComps G L A ∧ K ∈ critComps G L B} with h𝒦
  have h𝒦m : MeasurableSet (⋃₀ 𝒦) := by
    have h1 : ⋃₀ 𝒦 = {x | (x ∈ ⋃₀ critComps G L A ∧ x ∈ ⋃₀ critComps G L B) ∧
        ∀ y, R.r x y → ((∃ K ∈ critComps G L A, x ∈ K ∧ y ∈ K) ↔ ∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K)} := by
      ext x
      constructor
      · rintro ⟨K, ⟨h1, h2⟩, hx⟩
        refine ⟨⟨⟨K, h1, hx⟩, K, h2, hx⟩, fun y _ => ⟨?_, ?_⟩⟩
        · rintro ⟨N, hN, hx', hy⟩; exact ⟨K, h2, hx, hCA.eq_of_mem hN h1 hx' hx ▸ hy⟩
        · rintro ⟨N, hN, hx', hy⟩; exact ⟨K, h1, hx, hCB.eq_of_mem hN h2 hx' hx ▸ hy⟩
      · rintro ⟨⟨⟨K, hK, hx⟩, N, hN, hx'⟩, h2⟩
        have h3 : K = N := by
          ext y
          constructor
          · intro hy
            obtain ⟨N', hN', hx'', hy'⟩ := (h2 y (hCA.rel K hK x hx y hy)).1 ⟨K, hK, hx, hy⟩
            exact hCB.eq_of_mem hN' hN hx'' hx' ▸ hy'
          · intro hy
            obtain ⟨N', hN', hx'', hy'⟩ := (h2 y (hCB.rel N hN x hx' y hy)).2 ⟨N, hN, hx', hy⟩
            exact hCA.eq_of_mem hN' hK hx'' hx ▸ hy'
        exact ⟨K, ⟨hK, h3 ▸ hN⟩, hx⟩
    rw [h1]
    exact ((hCA.measurableSet_sUnion.mem.and hCB.measurableSet_sUnion.mem).and
      (R.measurable_forall (Q := fun x y => (∃ K ∈ critComps G L A, x ∈ K ∧ y ∈ K) ↔ ∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K)
        measurable_id (hCA.measurable.iff hCB.measurable))).setOf
  have hfam : R.IsFam 𝒦 := isFam_of_subset hG hA (fun K hK => oddComps_subset hK.1.1.1) h𝒦m
  obtain ⟨T, hTs, hT, hT1⟩ := hfam.exists_transversal hφ hφm
  have hABm : MeasurableSet (A ∩ B) := hA.inter hB
  -- different points of `A ∩ B` outside `Z` give different common members
  have h1 : μ ((A ∩ B) \ Z) ≤ μ T := by
    refine R.measure_le_of_injOn (S := fun z w => (∃ K ∈ critComps G L A, M z ∈ K ∧ w ∈ K) ∧ M z ∈ goodPart G L A M) ?_ ?_
      (hABm.diff hZm) hT ?_ ?_
    · exact (hCA.measurable.comp ((hMm.comp measurable_fst).prodMk measurable_snd)).and
        ((measurableSet_goodPart hCA hMm).mem.comp (hMm.comp measurable_fst))
    · rintro z w ⟨⟨K, hK, hz, hw⟩, -⟩; exact R.trans (hM.rel hG z) (hCA.rel K hK _ hz _ hw)
    · rintro z ⟨⟨hzA, hzB⟩, hzZ⟩
      obtain ⟨K, hK, hKB, hzK⟩ := common_member hM hL hzA hzB fun x hx =>
        ⟨fun h => hzZ ⟨x, .inl h, hx⟩, fun h => hzZ ⟨x, .inr h, hx⟩⟩
      obtain ⟨w, ⟨hwK, hwT⟩, -⟩ := hT1 K ⟨hK.mem, hKB⟩
      exact ⟨w, hwT, ⟨K, hK.mem, hzK, hwK⟩, K, hK, hzK⟩
    · rintro w - z ⟨⟨hzA, -⟩, -⟩ z' ⟨⟨hzA', -⟩, -⟩ ⟨⟨K, hK, hzK, hwK⟩, N, hN, hzN⟩ ⟨⟨K', hK', hzK', hwK'⟩, -⟩
      obtain rfl := hCA.eq_of_mem hK hK' hwK hwK'
      obtain rfl := hCA.eq_of_mem hK hN.mem hzK hzN
      have h2 := hN.exit.unique ⟨hzK, by rw [hM.invol]; exact fun h => hN.notMem h hzA⟩
        ⟨hzK', by rw [hM.invol]; exact fun h => hN.notMem h hzA'⟩
      exact hM.injective h2
  -- condition (3) for `A ∩ B` and the common members
  have h2 := hgap (A ∩ B) hABm 𝒦 common_subset h𝒦m
  rw [hfam.count_eq_measure hT hTs hT1] at h2
  have h3 : μ.real (A ∩ B) - μ.real Z ≤ μ.real T := by
    have h4 : μ.real (A ∩ B) ≤ μ.real ((A ∩ B) \ Z) + μ.real Z :=
      (measureReal_mono (s₂ := (A ∩ B) \ Z ∪ Z) fun x hx => by
        by_cases h : x ∈ Z
        exacts [.inr h, .inl ⟨hx, h⟩]).trans (measureReal_union_le _ _)
    have h5 : μ.real ((A ∩ B) \ Z) ≤ μ.real T := ENNReal.toReal_mono (by finiteness) h1
    linarith
  have h4 : μ.real (symmDiff A B) ≤ μ.real (A ∩ B ∪ ⋃₀ 𝒦)ᶜ := by
    refine measureReal_mono ?_
    rintro x (⟨hx, hx'⟩ | ⟨hx, hx'⟩) (h | ⟨K, hK, hxK⟩)
    · exact hx' h.2
    · exact (mem_oddComps_iff hK.1.1.1 hxK).1 hx
    · exact hx' h.1
    · exact (mem_oddComps_iff hK.2.1.1 hxK).1 hx
  have h5 : μ.real (A ∩ B) ≤ μ.real (A ∩ B ∪ ⋃₀ 𝒦) := measureReal_mono subset_union_left
  have h6 : η * (μ.real (A ∩ B) * μ.real (symmDiff A B)) ≤ η * μ.real (A ∩ B ∪ ⋃₀ 𝒦)ᶜ * μ.real (A ∩ B ∪ ⋃₀ 𝒦) := by
    rw [mul_assoc, mul_comm (μ.real (A ∩ B))]
    gcongr
  change μ.real T ≤ _ at h2
  linarith

end Measurable

end Paper10
