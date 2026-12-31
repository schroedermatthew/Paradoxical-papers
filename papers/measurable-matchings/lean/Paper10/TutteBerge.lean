import Paper10.Factor
import Paper10.Local
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Paper 10: the finite Tutte–Berge formula (proof of Proposition 14)

If a maximum matching of a finite graph leaves `a` vertices uncovered, then some set `S` of vertices leaves exactly `|S| + a` odd components
(`tutte_berge`). For `a ≤ 1` the empty set works by parity. For `a ≥ 2` we add `a - 2` new vertices that are adjacent to each other and to
every old vertex, and apply Tutte's theorem.
-/

namespace Paper10

open Set Function

/-- **Components of a part of a graph.** Suppose that every neighbor of a surviving point of the range of `f` lies in the range or is deleted.
Then the components of these points are the images of the components of the induced graph. -/
theorem comp_image {W V : Type*} {H : SimpleGraph V} {f : W → V} {A : Set V} {S : Set W} (hS : f ⁻¹' A = S)
    (hcl : ∀ v ∉ S, ∀ w, H.Adj (f v) w → w ∈ range f ∨ w ∈ A) {v : W} (hv : v ∉ S) :
    comp H A (f v) = f '' comp (H.comap f) S v := by
  have hS' : ∀ u, f u ∈ A ↔ u ∈ S := fun u => by rw [← hS]; exact Iff.rfl
  refine Subset.antisymm ?_ ?_
  · refine comp_subset_of_closed ⟨v, mem_comp_self, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩ w e hw
    have huS : u ∉ S := notMem_of_mem_comp hv hu
    obtain ⟨u', rfl⟩ := (hcl u huS w e).resolve_right hw
    refine ⟨u', ?_, rfl⟩
    rw [← comp_eq_of_mem hu]
    exact (adj_comp huS mem_comp_self (show (H.comap f).Adj u u' from e)).resolve_left fun h => hw ((hS' u').2 h)
  · rw [image_subset_iff]
    refine comp_subset_of_closed (K := f ⁻¹' comp H A (f v)) mem_comp_self fun u hu u' e hu' => ?_
    have h1 : f v ∉ A := fun h => hv ((hS' v).1 h)
    exact (adj_comp h1 hu (show H.Adj (f u) (f u') from e)).resolve_left fun h => hu' ((hS' u').1 h)

/-- If all points outside the range of `f` are deleted, then the numbers of odd components agree. -/
theorem ncard_oddComps_image {W V : Type*} {H : SimpleGraph V} {f : W → V} (hf : Injective f) {A : Set V} {S : Set W} (hS : f ⁻¹' A = S)
    (hA : (range f)ᶜ ⊆ A) : (oddComps H A).ncard = (oddComps (H.comap f) S).ncard := by
  have hcl : ∀ v ∉ S, ∀ w, H.Adj (f v) w → w ∈ range f ∨ w ∈ A := fun v _ w _ => by
    by_cases h : w ∈ range f
    · exact .inl h
    · exact .inr (hA h)
  have h1 : oddComps H A = image f '' oddComps (H.comap f) S := by
    ext K
    constructor
    · rintro ⟨x, hx, rfl, h2, h3⟩
      obtain ⟨v, rfl⟩ : x ∈ range f := by_contra fun h => hx (hA h)
      have hv : v ∉ S := by rw [← hS]; exact hx
      rw [comp_image hS hcl hv] at h2 h3 ⊢
      rw [ncard_image_of_injective _ hf] at h3
      exact ⟨_, ⟨v, hv, rfl, Finite.of_finite_image h2 hf.injOn, h3⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl, h2, h3⟩, rfl⟩
      refine ⟨f v, by rw [← hS] at hv; exact hv, (comp_image hS hcl hv).symm, h2.image f, ?_⟩
      rwa [ncard_image_of_injective _ hf]
  rw [h1, ncard_image_of_injective _ hf.image_injective]

variable {V : Type*} [Finite V] {H : SimpleGraph V} {m : V → V}

/-- The number of vertices has the same parity as the number of uncovered vertices. -/
theorem parity_fixed (hm : IsMatching H m) : Nat.card V % 2 = {v | m v = v}.ncard % 2 := by
  have h1 : Even {v | m v ≠ v}.ncard := even_ncard_of_invol (toFinite _) (fun v hv h => hv (hm.injective h)) (fun v hv => hv) hm.invol
  have h2 := ncard_add_ncard_compl {v | m v = v}
  rw [show {v | m v = v}ᶜ = {v | m v ≠ v} from rfl] at h2
  rw [Nat.even_iff] at h1; omega

/-- The number of odd components after deleting `S` has the parity of `|V| - |S|`. -/
theorem parity_components (S : Set V) : ((oddComps H S).ncard + S.ncard) % 2 = Nat.card V % 2 := by
  have h1 := parity_oddComps (G := H) (B := S) (L := Sᶜ) (toFinite _) (fun x hx => hx) fun x hx y hy => notMem_of_mem_comp hx hy
  have h2 : {C | C ∈ oddComps H S ∧ C ⊆ Sᶜ} = oddComps H S := by
    ext C
    exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => (mem_oddComps_iff h hx).1⟩⟩
  rw [h2] at h1
  have h3 := ncard_add_ncard_compl S
  omega

/-- **The upper bound.** Every odd component contains an uncovered vertex or a vertex whose partner lies in `S`. -/
theorem ncard_oddComps_le (hm : IsMatching H m) (S : Set V) : (oddComps H S).ncard ≤ S.ncard + {v | m v = v}.ncard := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : oddComps H S = ∅ := eq_empty_of_forall_notMem fun K ⟨x, _⟩ => hV.false x
    rw [h1, ncard_empty]; exact Nat.zero_le _
  have h1 : ∀ K : Set V, ∃ t, K ∈ oddComps H S → t ∈ K ∧ (m t = t ∨ m t ∈ S) := fun K => by
    by_cases hK : K ∈ oddComps H S
    · by_contra! h
      obtain ⟨x, -, -, hfin, hodd⟩ := id hK
      have h2 : ∀ t ∈ K, m t ≠ t ∧ m t ∉ S := fun t ht => (h t).2 ht
      refine Nat.not_even_iff_odd.2 hodd (even_ncard_of_invol hfin (fun t ht => ?_) (fun t ht => (h2 t ht).1) hm.invol)
      obtain ⟨h3, h4⟩ := mem_oddComps_iff hK ht
      rw [h4]
      exact (adj_comp h3 mem_comp_self (hm.adj t (h2 t ht).1)).resolve_left (h2 t ht).2
    · exact ⟨hV.some, fun h => absurd h hK⟩
  choose t ht using h1
  refine (ncard_le_ncard_of_injOn (fun K => m (t K)) (fun K hK => ?_) (fun K hK L hL h => ?_) (toFinite _)).trans (ncard_union_le S {v | m v = v})
  · rcases (ht K hK).2 with h | h
    · exact .inr (by rw [mem_ofPred_eq, hm.invol]; exact h.symm)
    · exact .inl h
  · have h2 : t K = t L := hm.injective h
    rw [(mem_oddComps_iff hK (ht K hK).1).2, (mem_oddComps_iff hL (ht L hL).1).2, h2]

/-- The graph `H` with `k` new vertices that are adjacent to each other and to every old vertex. -/
def cone (H : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := ⟨by rintro (u | i) (v | j) h; exacts [h.symm, trivial, trivial, h.symm]⟩
  loopless := ⟨by rintro (u | i) h; exacts [H.loopless.irrefl u h, h rfl]⟩

/-- **The Tutte–Berge formula.** If a matching of a finite graph leaves `a` vertices uncovered, and no matching leaves fewer vertices uncovered,
then some set `S` of vertices leaves exactly `|S| + a` odd components. -/
theorem tutte_berge (hm : IsMatching H m) (hmax : ∀ n, IsMatching H n → {v | m v = v}.ncard ≤ {v | n v = v}.ncard) :
    ∃ S : Set V, (oddComps H S).ncard = S.ncard + {v | m v = v}.ncard := by
  classical
  have := Fintype.ofFinite V
  set a := {v | m v = v}.ncard with ha
  have hV := parity_fixed hm
  -- it suffices to find a set with at least `|S| + a - 1` odd components
  suffices h : ∃ S : Set V, S.ncard + a ≤ (oddComps H S).ncard + 1 by
    obtain ⟨S, hS⟩ := h
    have h1 := ncard_oddComps_le hm S
    have h2 := parity_components (H := H) S
    exact ⟨S, by omega⟩
  rcases Nat.lt_or_ge a 2 with h2 | h2
  · exact ⟨∅, by rw [ncard_empty]; omega⟩
  -- the graph with `a - 2` new vertices
  let H' := cone H (a - 2)
  have hcard : Nat.card (V ⊕ Fin (a - 2)) = Nat.card V + (a - 2) := by rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (a - 2)), Fintype.card_fin]
  -- it has no perfect matching
  have hno : ∃ S : Set (V ⊕ Fin (a - 2)), S.ncard < (oddComps H' S).ncard := by
    by_contra! h
    obtain ⟨n, hn, h3, -⟩ := tutte_set (G := H') finite_univ fun S _ => by rw [compl_univ, empty_union]; exact h S
    -- its restriction to `H` leaves at most `a - 2` vertices uncovered
    let n' : V → V := fun v => match n (.inl v) with
      | .inl u => u
      | .inr _ => v
    have h4 : ∀ v u, n (.inl v) = .inl u → n' v = u := fun v u h => by simp only [n', h]
    have h5 : ∀ v i, n (.inl v) = .inr i → n' v = v := fun v i h => by simp only [n', h]
    have hn' : IsMatching H n' := by
      refine ⟨fun v => ?_, fun v hv => ?_⟩
      · cases h6 : n (.inl v) with
        | inl u => rw [h4 v u h6]; exact h4 u v (by rw [← h6, hn.invol])
        | inr i => rw [h5 v i h6, h5 v i h6]
      · cases h6 : n (.inl v) with
        | inl u =>
          rw [h4 v u h6]
          have h7 := hn.adj (.inl v) (h3 _ (mem_univ _)).2
          rw [h6] at h7; exact h7
        | inr i => exact absurd (h5 v i h6) hv
    have h6 : {v | n' v = v}.ncard ≤ a - 2 := by
      have h7 : ∀ v ∈ {v | n' v = v}, ∃ i, n (.inl v) = .inr i := fun v hv => by
        cases h8 : n (.inl v) with
        | inl u => exact absurd (h8.trans (congrArg Sum.inl ((h4 v u h8).symm.trans hv))) (h3 _ (mem_univ _)).2
        | inr i => exact ⟨i, rfl⟩
      have h8 : (fun v => n (.inl v)) '' {v | n' v = v} ⊆ range (Sum.inr : Fin (a - 2) → V ⊕ Fin (a - 2)) := by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, hi⟩ := h7 v hv; exact ⟨i, hi.symm⟩
      have h9 := ncard_le_ncard h8 (toFinite _)
      rw [ncard_image_of_injective _ (show Injective fun v => n (.inl v) from fun u v h => Sum.inl_injective (hn.injective h)), ← image_univ, ncard_image_of_injective _ Sum.inr_injective,
        ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h9
      exact h9
    have h7 := hmax n' hn'
    omega
  obtain ⟨S', hS'⟩ := hno
  -- all new vertices are deleted
  have hnew : ∀ i, .inr i ∈ S' := by
    by_contra! h
    obtain ⟨i, hi⟩ := h
    have h3 : ∀ x ∉ S', comp H' S' x = comp H' S' (.inr i) := fun x hx => by
      by_cases h4 : x = .inr i
      · rw [h4]
      · refine (comp_eq_of_mem ((adj_comp hx mem_comp_self (show H'.Adj x (.inr i) from ?_)).resolve_left hi)).symm
        rcases x with u | j
        · exact trivial
        · exact fun h5 => h4 (congrArg Sum.inr h5)
    have h4 : oddComps H' S' ⊆ {comp H' S' (.inr i)} := by
      rintro K ⟨x, hx, rfl, -⟩; exact h3 x hx
    have h5 := (ncard_le_ncard h4 (toFinite _)).trans (ncard_singleton _).le
    have h6 : S'.ncard = 0 := by omega
    have h7 := parity_components (H := H') S'
    omega
  -- the old deleted vertices
  refine ⟨Sum.inl ⁻¹' S', ?_⟩
  have h3 : (oddComps H' S').ncard = (oddComps H (Sum.inl ⁻¹' S')).ncard :=
    ncard_oddComps_image (f := (Sum.inl : V → V ⊕ Fin (a - 2))) Sum.inl_injective rfl (by
      rintro (v | i) hx
      · exact absurd ⟨v, rfl⟩ hx
      · exact hnew i)
  have h4 : S'.ncard = (Sum.inl ⁻¹' S' : Set V).ncard + (a - 2) := by
    have h5 : S' = Sum.inl '' (Sum.inl ⁻¹' S' : Set V) ∪ range Sum.inr := by
      ext x
      rcases x with v | i
      · simp
      · simp [hnew i]
    have h6 : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S' : Set V)) (range (Sum.inr : Fin (a - 2) → V ⊕ Fin (a - 2))) :=
      Set.disjoint_left.2 (by rintro _ ⟨v, _, rfl⟩ ⟨i, h⟩; exact absurd h (by simp))
    conv_lhs => rw [h5]
    rw [ncard_union_eq h6 (toFinite _) (toFinite _), ncard_image_of_injective _ Sum.inl_injective, ← image_univ,
      ncard_image_of_injective _ Sum.inr_injective, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [h3] at hS'
  omega

end Paper10
