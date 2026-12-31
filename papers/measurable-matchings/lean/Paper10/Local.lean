import Paper10.Factor

/-!
# Paper 10: deleting vertices inside components (proof of Proposition 10, second step)

Let `K` be a component of `G - A`, let `S ⊆ K`, and let `B ⊇ A` be a set with `B ∩ K = S`. Then the components of `G - B` inside `K` are
the components of `K - S`. So `o_K(S)` is the number of odd components of `G - B` that are contained in `K`. The numbers `o_K(S)` and
`|K| - |S|` have the same parity.
-/

namespace Paper10

open Set Function

variable {X : Type*} {G : SimpleGraph X} {A B K L S : Set X} {x y : X}

/-- The number of odd components of `G - B` inside a finite union of components has the same parity as the size of this union. -/
theorem parity_oddComps (hL : L.Finite) (hLB : ∀ x ∈ L, x ∉ B) (hcl : ∀ x ∈ L, comp G B x ⊆ L) :
    {C | C ∈ oddComps G B ∧ C ⊆ L}.ncard % 2 = L.ncard % 2 := by
  induction hn : L.ncard using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases L.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h1 : {C | C ∈ oddComps G B ∧ C ⊆ (∅ : Set X)} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro C ⟨⟨y, -, rfl, -⟩, h2⟩
        exact h2 mem_comp_self
      rw [h1, ← hn, ncard_empty, ncard_empty]
    set C := comp G B x with hC
    have h1 : C ⊆ L := hcl x hx
    have h2 : (L \ C).ncard + C.ncard = L.ncard := ncard_sdiff_add_ncard_of_subset h1 hL
    have h3 : 0 < C.ncard := (ncard_pos (hL.subset h1)).2 ⟨x, mem_comp_self⟩
    -- the union without the component `C`
    have h4 := ih (L \ C).ncard (by omega) (hL.subset sdiff_subset) (fun y hy => hLB y hy.1) (fun y hy z hz => ⟨hcl y hy.1 hz, fun h5 =>
      hy.2 (by rw [hC, ← comp_eq_of_mem h5, comp_eq_of_mem hz]; exact mem_comp_self)⟩) rfl
    have hfin : {D | D ∈ oddComps G B ∧ D ⊆ L \ C}.Finite := (hL.subset sdiff_subset).finite_subsets.subset fun D hD => hD.2
    have h5 : ∀ D ∈ oddComps G B, D ⊆ L → D = C ∨ D ⊆ L \ C := by
      rintro D ⟨y, hy, rfl, -⟩ hDL
      by_cases h6 : y ∈ C
      · exact .inl (comp_eq_of_mem h6)
      · refine .inr fun z hz => ⟨hDL hz, fun h7 => h6 ?_⟩
        rw [hC, ← comp_eq_of_mem h7, comp_eq_of_mem hz]; exact mem_comp_self
    have h6 : C ∉ {D | D ∈ oddComps G B ∧ D ⊆ L \ C} := fun h7 => (h7.2 (mem_comp_self : x ∈ comp G B x)).2 mem_comp_self
    by_cases h7 : Odd C.ncard
    · have h8 : {D | D ∈ oddComps G B ∧ D ⊆ L} = insert C {D | D ∈ oddComps G B ∧ D ⊆ L \ C} := by
        ext D
        constructor
        · rintro ⟨hD, hDL⟩
          rcases h5 D hD hDL with h9 | h9
          exacts [.inl h9, .inr ⟨hD, h9⟩]
        · rintro (rfl | ⟨hD, h9⟩)
          · exact ⟨⟨x, hLB x hx, rfl, hL.subset h1, h7⟩, h1⟩
          · exact ⟨hD, h9.trans sdiff_subset⟩
      rw [h8, ncard_insert_of_notMem h6 hfin]
      rw [Nat.odd_iff] at h7
      omega
    · have h8 : {D | D ∈ oddComps G B ∧ D ⊆ L} = {D | D ∈ oddComps G B ∧ D ⊆ L \ C} := by
        ext D
        constructor
        · rintro ⟨hD, hDL⟩
          rcases h5 D hD hDL with rfl | h9
          · obtain ⟨-, -, -, -, h10⟩ := hD; exact absurd h10 h7
          · exact ⟨hD, h9⟩
        · rintro ⟨hD, h9⟩; exact ⟨hD, h9.trans sdiff_subset⟩
      rw [h8]
      rw [Nat.not_odd_iff_even, Nat.even_iff] at h7
      omega

/-- The components of `K - S` are the components of `G - B` inside `K`. -/
theorem comp_local (hK : ∀ y ∈ K, ∀ z, G.Adj y z → z ∉ A → z ∈ K) (hAB : A ⊆ B) (hBK : B ∩ K = S) (hx : x ∈ K) (hxB : x ∉ B) :
    comp G (Kᶜ ∪ S) x = comp G B x := by
  refine Subset.antisymm ?_ ?_
  · refine comp_subset_of_closed mem_comp_self fun y hy z e hz => ?_
    refine (adj_comp hxB hy e).resolve_left fun hzB => ?_
    have hzK : z ∈ K := by_contra fun h => hz (.inl h)
    exact hz (.inr (hBK ▸ ⟨hzB, hzK⟩))
  · have hxS : x ∉ Kᶜ ∪ S := by
      rintro (h | h)
      · exact h hx
      · rw [← hBK] at h; exact hxB h.1
    -- walk inside `G - B`
    have h2 : comp G B x ⊆ comp G (Kᶜ ∪ S) x ∩ K := by
      refine comp_subset_of_closed ⟨mem_comp_self, hx⟩ fun u hu v e hv => ?_
      have huS : u ∉ Kᶜ ∪ S := notMem_of_mem_comp hxS hu.1
      by_cases hvA : v ∈ A
      · exact absurd (hAB hvA) hv
      have hvK : v ∈ K := hK u hu.2 v e hvA
      refine ⟨(adj_comp hxS hu.1 e).resolve_left ?_, hvK⟩
      rintro (h | h)
      · exact h hvK
      · rw [← hBK] at h; exact hv h.1
    exact h2.trans inter_subset_left

/-- The number `o_K(S)` counts the odd components of `G - B` inside `K`. -/
theorem oddCount_eq (hK : ∀ y ∈ K, ∀ z, G.Adj y z → z ∉ A → z ∈ K) (hAB : A ⊆ B) (hBK : B ∩ K = S) :
    oddCount G K S = {C | C ∈ oddComps G B ∧ C ⊆ K}.ncard := by
  rw [oddCount]
  congr 1
  ext C
  constructor
  · rintro ⟨x, hx, rfl, h1, h2⟩
    have hxK : x ∈ K := by_contra fun h => hx (.inl h)
    have hxB : x ∉ B := fun h => hx (.inr (hBK ▸ ⟨h, hxK⟩))
    rw [comp_local hK hAB hBK hxK hxB] at h1 h2 ⊢
    exact ⟨⟨x, hxB, rfl, h1, h2⟩, (comp_subset_comp hAB x).trans (comp_subset_of_closed hxK hK)⟩
  · rintro ⟨⟨x, hxB, rfl, h1, h2⟩, h3⟩
    have hxK : x ∈ K := h3 mem_comp_self
    refine ⟨x, ?_, (comp_local hK hAB hBK hxK hxB).symm, h1, h2⟩
    rintro (h | h)
    · exact h hxK
    · rw [← hBK] at h; exact hxB h.1

/-- The numbers `o_K(S)` and `|K| - |S|` have the same parity. So `o_K(S) ≥ |S|` implies `o_K(S) ≥ |S| + 1` if `|K|` is odd. -/
theorem lt_oddCount (hKfin : K.Finite) (hodd : Odd K.ncard) (hSK : S ⊆ K) (h : S.ncard ≤ oddCount G K S) : S.ncard + 1 ≤ oddCount G K S := by
  have h1 : oddCount G K S = {C | C ∈ oddComps G (Kᶜ ∪ S) ∧ C ⊆ K \ S}.ncard := by
    rw [oddCount]
    congr 1
    ext C
    refine ⟨fun hC => ⟨hC, ?_⟩, fun hC => hC.1⟩
    obtain ⟨x, hx, rfl, -⟩ := hC
    intro y hy
    have h2 := notMem_of_mem_comp hx hy
    exact ⟨by_contra fun h3 => h2 (.inl h3), fun h3 => h2 (.inr h3)⟩
  have h2 := parity_oddComps (G := G) (B := Kᶜ ∪ S) (hKfin.subset (sdiff_subset (t := S))) (fun x hx => by
    rintro (h3 | h3)
    exacts [h3 hx.1, hx.2 h3]) fun x hx y hy => by
      have h3 : x ∉ Kᶜ ∪ S := by
        rintro (h4 | h4)
        exacts [h4 hx.1, hx.2 h4]
      have h2 := notMem_of_mem_comp h3 hy
      exact ⟨by_contra fun h3 => h2 (.inl h3), fun h3 => h2 (.inr h3)⟩
  have h3 := ncard_sdiff_add_ncard_of_subset hSK hKfin
  rw [← h1] at h2
  rw [Nat.odd_iff] at hodd
  omega

end Paper10
