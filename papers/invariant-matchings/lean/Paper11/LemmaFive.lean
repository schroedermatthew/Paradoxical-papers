import Paper11.Separation
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Paper 11, Lemma 5 (Section 4.4): adding a matching to a forest

A forest is presented by finitely many named clopen matchings. The swaps of two disjoint clopen sets that carry one filling pair to another form
a nonempty completely metrizable space. Those whose addition keeps the graph a forest are dense in it.

The proof eliminates cycles length by length. If there are no cycles of length at most `n`, then small cells are separated by the graph
without the new matching. They are reconnected one after the other by `exists_cell`, and all cycles of length at most `n + 1` disappear. The
category theorem of Baire finishes the proof.
-/

namespace Paper11

open Set Function TopologicalSpace

namespace Sys

variable {I X : Type*} {M : Sys I X} {i : I} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [TotallyDisconnectedSpace X] {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ κ' : Charge X (F × Γ)}
  {A B : Set X}

theorem isInv_restr {W : Set X} {τ : X → X} (h1 : ∀ x, τ (τ x) = x) (h2 : ∀ x ∈ W, τ x ∈ W) : IsInv W (restr W τ) := by
  refine ⟨fun x => ?_, fun x hx => by rw [restr_of_mem hx]; exact h2 x hx, fun x hx => restr_of_notMem hx⟩
  by_cases hx : x ∈ W
  · rw [restr_of_mem hx, restr_of_mem (h2 x hx), h1]
  · rw [restr_of_notMem hx, restr_of_notMem hx]

/-- **Eliminating one length.** Near a swap without cycles of length at most `m + 1` there is one without cycles of length at most `m + 2`. -/
theorem noCyc_step [Finite I] (hM : M.Top) (hF : M.Forest) (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B) (hf : FillsOn κ A)
    (hf' : FillsOn κ' B) {m : ℕ} {τ : SwapSpace κ κ' A B} (hτ : (M.put i τ).NoCyc (m + 1)) {N : Set (SwapSpace κ κ' A B)} (hN : N ∈ nhds τ) :
    ∃ θ ∈ N, (M.put i θ).NoCyc (m + 2) := by
  -- a first partition into separated cells, and a neighborhood of `τ` in which the separation persists
  obtain ⟨r₁, P₁, hP₁c, -, -, hP₁, hsep⟩ := exists_clopen_partition hA (p := fun O => ∃ N ∈ nhds τ, ∀ θ ∈ N, ∀ w : List I, w.length ≤ m →
      Red (i :: (w ++ [i])) → ∀ x ∈ O ∪ τ.1 ⁻¹' O, (M.put i θ).Ok w x → (M.put i θ).go w x ∉ O ∪ τ.1 ⁻¹' O)
    (fun U V hUV ⟨N, hN, h⟩ => ⟨N, hN, fun θ hθ w hw hr x hx hok hgo =>
      h θ hθ w hw hr x (union_subset_union hUV (preimage_mono hUV) hx) hok (union_subset_union hUV (preimage_mono hUV) hgo)⟩)
    fun a ha => sep_local hM hA hB hτ ha
  choose N₁ hN₁ hsep using hsep
  -- a finer partition such that all swaps with the same images of its cells lie in this neighborhood
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_small_cells τ (Filter.inter_mem hN (Filter.iInter_mem.2 hN₁))
  obtain ⟨r, P, hP, -, hPd, hPA, hPp⟩ := exists_clopen_partition hA (p := fun O => p O ∧ ∃ l, O ⊆ P₁ l)
    (fun U V hUV h => ⟨hp1 U V hUV h.1, h.2.imp fun l => hUV.trans⟩) fun x hx => by
      obtain ⟨O, h1, h2, h3⟩ := hp2 x
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hP₁.symm ▸ hx : x ∈ ⋃ l, P₁ l)
      exact ⟨O ∩ P₁ l, h1.inter (hP₁c l).2, ⟨h2, hl⟩, hp1 _ _ inter_subset_left h3, l, inter_subset_right⟩
  have hPsub : ∀ k, P k ⊆ A := fun k => hPA ▸ subset_iUnion P k
  -- the cells together with their images
  let C : Fin r → Set X := fun k => P k ∪ τ.1 ⁻¹' P k
  have hC : ∀ k, IsClopen (C k) := fun k => (hP k).union ((hP k).preimage τ.1.continuous)
  have hCAB : ∀ k, C k ⊆ A ∪ B := fun k => union_subset_union (hPsub k) (τ.2.1.preimage_subset (hPsub k))
  have hCd : ∀ k k', k ≠ k' → Disjoint (C k) (C k') := fun k k' hk => by
    have h1 : ∀ k k', Disjoint (P k) (τ.1 ⁻¹' P k') := fun k k' => hd.mono (hPsub k) (τ.2.1.preimage_subset (hPsub k'))
    exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hPd hk, h1 k k'⟩, disjoint_union_right.2 ⟨(h1 k' k).symm, (hPd hk).preimage τ.1⟩⟩
  let W : ℕ → Set X := fun l => ⋃ k : Fin r, ⋃ _ : k.1 < l, C k
  have hW : ∀ l, IsClopen (W l) := fun l => isClopen_iUnion_of_finite fun k => isClopen_iUnion_of_finite fun _ => hC k
  have hWAB : ∀ l, W l ⊆ A ∪ B := fun l => iUnion₂_subset fun k _ => hCAB k
  have hWr : A ∪ B ⊆ W r := by
    have h1 : ∀ x ∈ A, ∃ k, x ∈ P k := fun x hx => mem_iUnion.1 (hPA.symm ▸ hx : x ∈ ⋃ k, P k)
    rintro x (hx | hx)
    · obtain ⟨k, hk⟩ := h1 x hx
      exact mem_iUnion₂.2 ⟨k, k.2, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := h1 _ (τ.2.1.right x hx)
      exact mem_iUnion₂.2 ⟨k, k.2, Or.inr hk⟩
  have hCinv : ∀ θ : SwapSpace κ κ' A B, (∀ k, θ.1 ⁻¹' P k = τ.1 ⁻¹' P k) → ∀ k, ∀ x ∈ C k, θ.1 x ∈ C k := fun θ h k x hx => by
    rcases hx with hx | hx
    · refine Or.inr ?_
      rw [← h k, mem_preimage, θ.2.1.invol]; exact hx
    · rw [← h k] at hx; exact Or.inl hx
  have hWi : ∀ θ : SwapSpace κ κ' A B, (∀ k, θ.1 ⁻¹' P k = τ.1 ⁻¹' P k) → ∀ l, IsInv (W l) (restr (W l) θ.1) := fun θ h l =>
    isInv_restr θ.2.1.invol fun x hx => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨k, hk, hCinv θ h k x hxk⟩
  -- reconnect the cells in order
  have key : ∀ l ≤ r, ∃ θ : SwapSpace κ κ' A B, ∃ h : ∀ k, θ.1 ⁻¹' P k = τ.1 ⁻¹' P k, (M.set i (hWi θ h l)).NoCyc (m + 2) := by
    intro l
    induction l with
    | zero =>
      refine fun _ => ⟨τ, fun _ => rfl, (forest_iff.1 hF (m + 2)).merge id fun j x hx => ⟨j, rfl, ?_⟩⟩
      by_cases hj : j = i
      · subst hj
        rw [set_act_self] at hx
        obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 hx
        exact absurd hk (Nat.not_lt_zero _)
      · rw [set_act_of_ne _ hj] at hx
        rw [set_t_of_ne _ hj]
        exact ⟨hx, rfl⟩
    | succ l ih =>
      intro hl
      obtain ⟨θ, h, hcyc⟩ := ih (by omega)
      let k : Fin r := ⟨l, by omega⟩
      have hCk : C k = P k ∪ θ.1 ⁻¹' P k := by rw [h k]
      have hWC : Disjoint (C k) (W l) := disjoint_iUnion₂_right.2 fun k' hk' => hCd k k' fun e => by
        have h1 : k.1 = k'.1 := congrArg Fin.val e
        change l = k'.1 at h1
        omega
      have hM₁ : (M.set i (hWi θ h l)).Top := hM.set _ (hW l) (continuous_restr (hW l) θ.1.continuous)
      have hθN := hp3 P hPA (fun k => (hPp k).1) θ h
      -- the names of the cells below `l` and of the cell `l` both go to the name of the new matching
      let c : Option I → I := fun o => o.getD i
      have hsep' : ∀ w : List (Option I), w ≠ [] → w.length + 2 ≤ m + 2 → Red w → ∀ x ∈ P k ∪ θ.1 ⁻¹' P k,
          (M.set i (hWi θ h l)).option.Ok w x → (M.set i (hWi θ h l)).option.go w x ∉ P k ∪ θ.1 ⁻¹' P k := fun w hne hlen hr x hx hok hgo => by
        rw [← hCk] at hx hgo
        have hnone : none ∉ w := fun h1 => by
          obtain ⟨y, hy⟩ := mem_act_of_ok hok none h1
          exact hy
        -- the same walk with the cell as one more matching at both ends
        have hinv : IsInv (C k) (restr (C k) θ.1) := isInv_restr θ.2.1.invol (hCinv θ h k)
        let N₂ := (M.set i (hWi θ h l)).option.set none hinv
        have h1 : ∀ o, ∀ y ∈ N₂.act o, y ∈ (M.put i θ).act (c o) := fun o y hy => by
          rcases o with _ | j
          · rw [set_act_self] at hy
            exact mem_put.2 (hCAB k hy)
          · rw [set_act_of_ne _ (by simp)] at hy
            change y ∈ (M.set i (hWi θ h l)).act j at hy
            change y ∈ (M.put i θ).act j
            by_cases hj : j = i
            · subst hj
              rw [set_act_self] at hy
              exact mem_put.2 (hWAB l hy)
            · rw [set_act_of_ne _ hj] at hy
              rw [put, set_act_of_ne _ hj]; exact hy
        have h2 : ∀ o, ∀ y ∈ N₂.act o, id (N₂.t o y) = (M.put i θ).t (c o) (id y) := fun o y hy => by
          rcases o with _ | j
          · rw [set_act_self] at hy
            rw [set_t_self, id, restr_of_mem hy]
            exact (put_t θ y).symm
          · rw [set_act_of_ne _ (by simp)] at hy
            rw [set_t_of_ne _ (by simp)]
            change y ∈ (M.set i (hWi θ h l)).act j at hy
            change (M.set i (hWi θ h l)).t j y = (M.put i θ).t j y
            by_cases hj : j = i
            · subst hj
              rw [set_act_self] at hy
              rw [set_t_self, restr_of_mem hy, put_t]
            · rw [put, set_t_of_ne _ hj, set_t_of_ne _ hj]
        have h3 : ∀ o o', o ≠ o' → c o = c o' → Disjoint (N₂.act o) (N₂.act o') := fun o o' ho hc => by
          have h4 : ∀ j, c (some j) = i → N₂.act (some j) = W l := fun j hj => by
            have h5 : j = i := hj
            subst h5
            rw [set_act_of_ne _ (by simp)]
            exact set_act_self (M := M) (hWi θ h l)
          have h5 : N₂.act none = C k := set_act_self hinv
          rcases o with _ | j <;> rcases o' with _ | j'
          · exact absurd rfl ho
          · rw [h4 j' hc.symm, h5]; exact hWC
          · rw [h4 j hc, h5]; exact hWC.symm
          · exact absurd (congrArg some hc) ho
        obtain ⟨h4, h5⟩ := set_walk (M := (M.set i (hWi θ h l)).option) hinv hnone x
        have h6 : N₂.Ok (none :: (w ++ [none])) (θ.1 x) := by
          rw [ok_cons, set_act_self, set_t_self, restr_of_mem (hCinv θ h k x hx), θ.2.1.invol, ok_append, h5, ok_cons, set_act_self]
          exact ⟨hCinv θ h k x hx, h4.2 hok, hgo, trivial⟩
        have h7 := red_map h3 (red_between hr hne hnone) h6
        have h8 := walk_map (f := id) h1 h2 (h4.2 hok)
        rw [List.map_cons, List.map_append] at h7
        obtain ⟨l₁, hl₁⟩ := (hPp k).2
        have h9 : C k ⊆ P₁ l₁ ∪ τ.1 ⁻¹' P₁ l₁ := union_subset_union hl₁ (preimage_mono hl₁)
        refine hsep l₁ θ (mem_iInter.1 hθN.2 l₁) (w.map c) (by rw [List.length_map]; omega) h7 x (h9 hx) h8.1 (h9 ?_)
        have h10 : (M.put i θ).go (w.map c) x = N₂.go w x := h8.2
        rw [h10, h5]; exact hgo
      have hdk : Disjoint (P k) (θ.1 ⁻¹' P k) := hd.mono (hPsub k) (θ.2.1.preimage_subset (hPsub k))
      obtain ⟨σ, hσ, hσc, hcyc'⟩ := exists_cell hM₁.option hcyc.option none (hP k) ((hP k).preimage θ.1.continuous) hdk (hf.mono (hPsub k))
        (hf'.mono (θ.2.1.preimage_subset (hPsub k))) (θ.2.2 (P k) (hPsub k) (hP k)).symm hsep'
      obtain ⟨τ', h1, h2, h3, h4⟩ := exists_replace θ.2.1 θ.2.2 hA hd (hPsub k) (hP k) hσ hσc
      have h5 : ∀ k', τ' ⁻¹' P k' = τ.1 ⁻¹' P k' := fun k' => by
        rw [← h k']
        ext x
        change τ' x ∈ P k' ↔ θ.1 x ∈ P k'
        by_cases hx : x ∈ P k ∪ θ.1 ⁻¹' P k
        swap
        · rw [h4 x hx]
        rw [h3 x hx]
        rcases hx with hx | hx
        · have h6 := θ.2.1.preimage_subset (hPsub k) (hσ.left x hx)
          have h7 := θ.2.1.left x (hPsub k hx)
          exact ⟨fun h8 => absurd h6 (disjoint_left.1 hd (hPsub k' h8)), fun h8 => absurd h7 (disjoint_left.1 hd (hPsub k' h8))⟩
        · have h6 := hσ.right x hx
          by_cases hk : k = k'
          · subst hk; exact ⟨fun _ => hx, fun _ => h6⟩
          · exact ⟨fun h8 => absurd h8 (disjoint_left.1 (hPd hk) h6), fun h8 => absurd h8 (disjoint_left.1 (hPd hk) hx)⟩
      refine ⟨⟨⟨τ', h1.cont⟩, h1, h2⟩, h5, hcyc'.merge c fun j x hx => ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [set_act_self] at hx
        rw [set_t_self, restr_of_mem hx]
        obtain ⟨k', hk', hxk⟩ := mem_iUnion₂.1 hx
        by_cases hkl : k'.1 < l
        · have h6 : x ∈ W l := mem_iUnion₂.2 ⟨k', hkl, hxk⟩
          refine ⟨some j, rfl, ?_, ?_⟩
          · rw [set_act_of_ne _ (by simp)]
            change x ∈ (M.set j (hWi θ h l)).act j
            rw [set_act_self]; exact h6
          · rw [set_t_of_ne _ (by simp)]
            change (M.set j (hWi θ h l)).t j x = τ' x
            rw [set_t_self, restr_of_mem h6, h4 x fun h7 => disjoint_left.1 hWC (hCk ▸ h7) h6]
        · have h6 : k' = k := Fin.ext (by change k'.1 = l; omega)
          subst h6
          refine ⟨none, rfl, ?_, ?_⟩
          · rw [set_act_self, ← hCk]; exact hxk
          · rw [set_t_self]
            exact (h3 x (hCk ▸ hxk)).symm
      · rw [set_act_of_ne _ hj] at hx
        refine ⟨some j, rfl, ?_, ?_⟩
        · rw [set_act_of_ne _ (by simp)]
          change x ∈ (M.set i (hWi θ h l)).act j
          rw [set_act_of_ne _ hj]; exact hx
        · rw [set_t_of_ne _ (by simp), set_t_of_ne _ hj]
          change (M.set i (hWi θ h l)).t j x = M.t j x
          rw [set_t_of_ne _ hj]
  obtain ⟨θ, h, hcyc⟩ := key r le_rfl
  refine ⟨θ, (hp3 P hPA (fun k => (hPp k).1) θ h).1, hcyc.set_mono θ.2.1.isInv hWr fun x hx => (restr_of_mem (hWr hx)).symm⟩

/-- **Lemma 5, density.** The swaps whose addition keeps the graph a forest are dense. -/
theorem dense_forest [Finite I] (hM : M.Top) (hF : M.Forest) (hi : M.act i = ∅) (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B)
    (hf : FillsOn κ A) (hf' : FillsOn κ' B) : Dense {θ : SwapSpace κ κ' A B | (M.put i θ).Forest} := by
  have hfam := isFamily_put (κ := κ) (κ' := κ') hM i hA hB
  have hbaire : BaireSpace (SwapSpace κ κ' A B) := by
    have := isCompletelyMetrizable_swapSpace (κ := κ) (κ' := κ') hA.1 hB.1
    infer_instance
  have h1 : {θ : SwapSpace κ κ' A B | (M.put i θ).Forest} = ⋂ n : ℕ, {θ | (M.put i θ).NoCyc (n + 1)} := by
    ext θ
    simp only [mem_iInter, mem_ofPred_eq, forest_iff]
    exact ⟨fun h n => h (n + 1), fun h n => (h n).mono (by omega)⟩
  rw [h1]
  refine dense_iInter_of_isOpen (fun n => hfam.isOpen_noCyc (n + 1)) fun n => ?_
  induction n with
  | zero =>
    refine dense_iff_closure_eq.2 (by
      have h2 : {θ : SwapSpace κ κ' A B | (M.put i θ).NoCyc (0 + 1)} = univ := eq_univ_of_forall fun θ w hw hl _ x hx hcl => by
        obtain ⟨j, rfl⟩ : ∃ j, w = [j] := by
          rcases w with _ | ⟨j, _ | ⟨j', w⟩⟩
          · exact absurd rfl hw
          · exact ⟨j, rfl⟩
          · simp at hl
        by_cases hj : j = i
        · subst hj
          have h3 : x ∈ A ∪ B := mem_put.1 hx.1
          exact θ.2.1.ne hd h3 ((put_t θ x).symm.trans hcl)
        · have h3 : j ∉ [i] := by simpa using hj
          have h4 := set_walk (M := M) (i := i) θ.2.1.isInv (w := [j]) (by simpa using Ne.symm hj) x
          exact hF [j] (by simp) red_singleton x (h4.1.1 hx) (h4.2 ▸ hcl)
      rw [h2, closure_univ])
  | succ n ih =>
    rw [dense_iff_inter_open]
    intro N hN hNe
    obtain ⟨τ, hτN, hτ⟩ := dense_iff_inter_open.1 ih N hN hNe
    obtain ⟨θ, hθ, hθ'⟩ := noCyc_step hM hF hA hB hd hf hf' hτ (hN.mem_nhds hτN)
    exact ⟨θ, hθ, hθ'⟩

/-- **Lemma 5.** Let a forest on a compact zero-dimensional metrizable space be presented by finitely many named clopen matchings, and let `A` and
`B` be disjoint clopen sets with filling pairs of equal totals. The homeomorphisms of `A` and `B` that carry one pair to the other, stored as
swaps, form a nonempty completely metrizable space. Those whose addition as a new matching keeps the graph a forest are dense in it. The new
matching gets a name `i` that is not used before. -/
theorem lemma5 [Finite I] (hM : M.Top) (hF : M.Forest) (hi : M.act i = ∅) (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B)
    (hf : FillsOn κ A) (hf' : FillsOn κ' B) (e : κ A = κ' B) : (SwapSpace κ κ' A B).Nonempty ∧ IsCompletelyMetrizableSpace (SwapSpace κ κ' A B) ∧
      Dense {θ : SwapSpace κ κ' A B | (M.put i θ).Forest} := by
  obtain ⟨τ, h1, h2⟩ := exists_swap hA hB hd hf hf' e
  exact ⟨⟨⟨τ, h1.cont⟩, h1, h2⟩, isCompletelyMetrizable_swapSpace hA.1 hB.1, dense_forest hM hF hi hA hB hd hf hf'⟩

end Sys

end Paper11
