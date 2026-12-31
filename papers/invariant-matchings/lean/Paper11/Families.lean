import Paper11.LemmaFive
import Mathlib.Basic.Finite.Sum

/-!
# Paper 11: adding countably many matchings (Section 4.4 and stages 2 and 3 of Section 7.4)

Lemma 5 is applied to the members of a countable family one after the other. Each new swap is chosen in a prescribed nonempty open set, and the
graph stays a forest. A cycle in the final graph uses finitely many edges, so it would lie in the graph of some step.

For a finite family this shows that the choices giving a forest are dense in the product of the spaces of swaps.
-/

namespace Paper11

open Set Function TopologicalSpace

namespace Sys

variable {I J K X : Type*}

/-- Two systems on the same space together. -/
def sum (M : Sys I X) (N : Sys J X) : Sys (I ⊕ J) X where
  act := Sum.elim M.act N.act
  t := Sum.elim M.t N.t
  inv := by
    rintro (i | j)
    · exact M.inv i
    · exact N.inv j

/-- The system with new names. -/
def comap (M : Sys I X) (c : K → I) : Sys K X := ⟨fun k => M.act (c k), fun k => M.t (c k), fun k => M.inv (c k)⟩

open Classical in
/-- Only the names in `S` keep their edges. -/
noncomputable def only (M : Sys I X) (S : Set I) : Sys I X where
  act i := if i ∈ S then M.act i else ∅
  t i := if i ∈ S then M.t i else id
  inv i := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h, ite_eq_left h]; exact M.inv i
    · rw [ite_eq_right h, ite_eq_right h]; exact isInv_empty

variable {M : Sys I X} {S : Set I} {i : I}

theorem only_act (h : i ∈ S) : (M.only S).act i = M.act i := ite_eq_left h
theorem only_t (h : i ∈ S) : (M.only S).t i = M.t i := ite_eq_left h
theorem only_act_of_notMem (h : i ∉ S) : (M.only S).act i = ∅ := ite_eq_right h
theorem only_t_of_notMem (h : i ∉ S) : (M.only S).t i = id := ite_eq_right h

theorem Forest.comap (h : M.Forest) {c : K → I} (hc : Injective c) : (M.comap c).Forest :=
  h.pullback id c (fun _ _ hij e => absurd (hc e) hij) (fun _ _ hx => hx) fun _ _ _ => rfl

variable [TopologicalSpace X]

theorem Top.sum {N : Sys J X} (hM : M.Top) (hN : N.Top) : (M.sum N).Top := by
  constructor
  · rintro (i | j)
    · exact hM.clopen i
    · exact hN.clopen j
  · rintro (i | j)
    · exact hM.cont i
    · exact hN.cont j

theorem Top.comap (hM : M.Top) (c : K → I) : (M.comap c).Top := ⟨fun k => hM.clopen (c k), fun k => hM.cont (c k)⟩

theorem Top.only (hM : M.Top) (S : Set I) : (M.only S).Top := by
  constructor <;> intro i <;> by_cases h : i ∈ S
  · rw [only_act h]; exact hM.clopen i
  · rw [only_act_of_notMem h]; exact isClopen_empty
  · rw [only_t h]; exact hM.cont i
  · rw [only_t_of_notMem h]; exact continuous_id

variable {G : Type*} [AddCommGroup G] {κ κ' : J → Charge X G} {A B : J → Set X}

/-- A family of swaps as a system of matchings. -/
def ofSwaps (θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j)) : Sys J X := ⟨fun j => A j ∪ B j, fun j => (θ j).1, fun j => (θ j).2.1.isInv⟩

theorem top_ofSwaps (hA : ∀ j, IsClopen (A j)) (hB : ∀ j, IsClopen (B j)) (θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j)) : (ofSwaps θ).Top :=
  ⟨fun j => (hA j).union (hB j), fun j => (θ j).1.continuous⟩

end Sys

open Sys

variable {I J X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
  {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ κ' : J → Charge X (F × Γ)} {A B : J → Set X}

/-- One member of the family is added. -/
theorem exists_next [Finite I] {M : Sys I X} (hM : M.Top) (hA : ∀ j, IsClopen (A j)) (hB : ∀ j, IsClopen (B j))
    (hd : ∀ j, Disjoint (A j) (B j)) (hf : ∀ j, FillsOn (κ j) (A j)) (hf' : ∀ j, FillsOn (κ' j) (B j))
    {N : ∀ j, Set (SwapSpace (κ j) (κ' j) (A j) (B j))} (hN : ∀ j, IsOpen (N j)) (hNe : ∀ j, (N j).Nonempty) {S : Set J} (hS : S.Finite) {j₀ : J}
    (hj₀ : j₀ ∉ S) (θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j)) (hF : (M.sum ((ofSwaps θ).only S)).Forest) :
    ∃ θ' : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j), θ' j₀ ∈ N j₀ ∧ (∀ j, j ≠ j₀ → θ' j = θ j) ∧
      (M.sum ((ofSwaps θ').only (insert j₀ S))).Forest := by
  classical
  have : Finite (insert j₀ S : Set J) := (hS.insert j₀).to_subtype
  let c : I ⊕ (insert j₀ S : Set J) → I ⊕ J := Sum.map id Subtype.val
  have hc : Injective c := Sum.map_injective.2 ⟨injective_id, Subtype.val_injective⟩
  let K := (M.sum ((ofSwaps θ).only S)).comap c
  have hK : K.Top := (hM.sum ((top_ofSwaps hA hB θ).only S)).comap c
  let k₀ : I ⊕ (insert j₀ S : Set J) := Sum.inr ⟨j₀, mem_insert j₀ S⟩
  have hk₀ : K.act k₀ = ∅ := only_act_of_notMem hj₀
  obtain ⟨τ, hτN, hτ⟩ := dense_iff_inter_open.1 (dense_forest hK (hF.comap hc) hk₀ (hA j₀) (hB j₀) (hd j₀) (hf j₀) (hf' j₀)) (N j₀) (hN j₀) (hNe j₀)
  refine ⟨update θ j₀ τ, by rw [update_self]; exact hτN, fun j hj => update_of_ne hj _ _, Forest.merge hτ c ?_⟩
  rintro (i | j) x hx
  · refine ⟨Sum.inl i, rfl, ?_, ?_⟩
    · rw [put, set_act_of_ne _ (by simp [k₀])]; exact hx
    · rw [put, set_t_of_ne _ (by simp [k₀])]; rfl
  · change x ∈ ((ofSwaps (update θ j₀ τ)).only (insert j₀ S)).act j at hx
    by_cases hj : j ∈ insert j₀ S
    swap
    · rw [only_act_of_notMem hj] at hx; exact absurd hx (notMem_empty x)
    rw [only_act hj] at hx
    change ∃ i, c i = Sum.inr j ∧ _ ∧ _ = ((ofSwaps (update θ j₀ τ)).only (insert j₀ S)).t j x
    rw [only_t hj]
    by_cases hj' : j = j₀
    · subst hj'
      refine ⟨k₀, rfl, mem_put.2 hx, (put_t τ x).trans ?_⟩
      change τ.1 x = (update θ j τ j).1 x
      rw [update_self]
    · have hjS : j ∈ S := (mem_insert_iff.1 hj).resolve_left hj'
      have h1 : (Sum.inr ⟨j, hj⟩ : I ⊕ (insert j₀ S : Set J)) ≠ k₀ := fun h => hj' (congrArg Subtype.val (Sum.inr.inj h))
      refine ⟨Sum.inr ⟨j, hj⟩, rfl, ?_, ?_⟩
      · rw [put, set_act_of_ne _ h1]
        change x ∈ ((ofSwaps θ).only S).act j
        rw [only_act hjS]; exact hx
      · rw [put, set_t_of_ne _ h1]
        change ((ofSwaps θ).only S).t j x = (update θ j₀ τ j).1 x
        rw [only_t hjS, update_of_ne hj']; rfl

/-- **Adding a countable family of matchings.** Every matching is chosen in a prescribed nonempty open set of swaps, and the graph stays a
forest. -/
theorem exists_family [Finite I] [Countable J] {M : Sys I X} (hM : M.Top) (hF : M.Forest) (hA : ∀ j, IsClopen (A j)) (hB : ∀ j, IsClopen (B j))
    (hd : ∀ j, Disjoint (A j) (B j)) (hf : ∀ j, FillsOn (κ j) (A j)) (hf' : ∀ j, FillsOn (κ' j) (B j))
    {N : ∀ j, Set (SwapSpace (κ j) (κ' j) (A j) (B j))} (hN : ∀ j, IsOpen (N j)) (hNe : ∀ j, (N j).Nonempty) :
    ∃ θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j), (∀ j, θ j ∈ N j) ∧ (M.sum (ofSwaps θ)).Forest := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat J
  let S : ℕ → Set J := fun n => {j | e j < n}
  have hS : ∀ n, (S n).Finite := fun n => (Set.finite_lt_nat n).preimage he.injOn
  let P : ℕ → (∀ j, SwapSpace (κ j) (κ' j) (A j) (B j)) → Prop := fun n θ => (∀ j ∈ S n, θ j ∈ N j) ∧ (M.sum ((ofSwaps θ).only (S n))).Forest
  have hstep : ∀ n θ, P n θ → ∃ θ', P (n + 1) θ' ∧ ∀ j ∈ S n, θ' j = θ j := fun n θ ⟨h1, h2⟩ => by
    by_cases h3 : ∃ j₀, e j₀ = n
    · obtain ⟨j₀, hj₀⟩ := h3
      have h4 : j₀ ∉ S n := fun h => absurd hj₀ (ne_of_lt h)
      have h5 : S (n + 1) = insert j₀ (S n) := by
        ext j
        simp only [S, mem_ofPred_eq, mem_insert_iff]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inr h
          · exact Or.inl (he (h.trans hj₀.symm))
        · rintro (rfl | h)
          · omega
          · omega
      obtain ⟨θ', h6, h7, h8⟩ := exists_next hM hA hB hd hf hf' hN hNe (hS n) h4 θ h2
      refine ⟨θ', ⟨fun j hj => ?_, by rw [h5]; exact h8⟩, fun j hj => h7 j fun h => h4 (h ▸ hj)⟩
      rw [h5] at hj
      rcases hj with rfl | hj
      · exact h6
      · rw [h7 j fun h => h4 (h ▸ hj)]; exact h1 j hj
    · have h5 : S (n + 1) = S n := by
        ext j
        simp only [S, mem_ofPred_eq]
        have h6 : e j ≠ n := fun h => h3 ⟨j, h⟩
        omega
      exact ⟨θ, ⟨by rw [h5]; exact h1, by rw [h5]; exact h2⟩, fun _ _ => rfl⟩
  choose θ₀ _ using hNe
  have h0 : P 0 θ₀ := by
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), hF.merge Sum.inl ?_⟩
    rintro (i | j) x hx
    · exact ⟨i, rfl, hx, rfl⟩
    · change x ∈ ((ofSwaps θ₀).only (S 0)).act j at hx
      rw [only_act_of_notMem (fun h => Nat.not_lt_zero _ h : j ∉ S 0)] at hx
      exact absurd hx (notMem_empty x)
  choose next hnext using hstep
  let s : ∀ n, {θ // P n θ} := fun n => Nat.rec ⟨θ₀, h0⟩ (fun n θ => ⟨next n θ.1 θ.2, (hnext n θ.1 θ.2).1⟩) n
  have hs : ∀ n, ∀ j ∈ S n, (s (n + 1)).1 j = (s n).1 j := fun n => (hnext n (s n).1 (s n).2).2
  have hs' : ∀ m n, m ≤ n → ∀ j ∈ S m, (s n).1 j = (s m).1 j := fun m n hmn => by
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih => exact fun j hj => (hs n j (lt_of_lt_of_le hj hmn)).trans (ih j hj)
  let θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j) := fun j => (s (e j + 1)).1 j
  have hθ : ∀ n, ∀ j ∈ S n, θ j = (s n).1 j := fun n j hj => (hs' (e j + 1) n hj j (Nat.lt_succ_self _)).symm
  refine ⟨θ, fun j => (s (e j + 1)).2.1 j (Nat.lt_succ_self _), fun w hw hr x hx => ?_⟩
  -- a walk uses finitely many names, so it is a walk of some step
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, Sum.inr j ∈ w → e j < n := by
    refine ⟨((w.map fun a => Sum.elim (fun _ => 0) (fun j => e j) a).sum + 1), fun j hj => Nat.lt_succ_of_le ?_⟩
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨Sum.inr j, hj, rfl⟩)
  have h1 : ∀ a ∈ w, (M.sum ((ofSwaps (s n).1).only (S n))).act a = (M.sum (ofSwaps θ)).act a ∧
      (M.sum ((ofSwaps (s n).1).only (S n))).t a = (M.sum (ofSwaps θ)).t a := by
    rintro (i | j) ha
    · exact ⟨rfl, rfl⟩
    · have h2 : j ∈ S n := hn j ha
      refine ⟨only_act h2, (only_t h2).trans ?_⟩
      change (((s n).1 j).1 : X → X) = (θ j).1
      rw [hθ n j h2]
  obtain ⟨h2, h3⟩ := ok_congr (x := x) h1
  have h4 := (s n).2.2 w hw hr x (h2.2 hx)
  rwa [h3] at h4

/-- **The product observation after Lemma 5.** For finitely many new matchings the choices that give a forest are dense in the product of the
spaces of swaps. -/
theorem dense_family [Finite I] [Finite J] {M : Sys I X} (hM : M.Top) (hF : M.Forest) (hA : ∀ j, IsClopen (A j)) (hB : ∀ j, IsClopen (B j))
    (hd : ∀ j, Disjoint (A j) (B j)) (hf : ∀ j, FillsOn (κ j) (A j)) (hf' : ∀ j, FillsOn (κ' j) (B j)) :
    Dense {θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j) | (M.sum (ofSwaps θ)).Forest} := by
  rw [dense_iff_inter_open]
  intro N hN ⟨θ₀, hθ₀⟩
  obtain ⟨u, hu, huN⟩ := isOpen_pi_iff'.1 hN θ₀ hθ₀
  obtain ⟨θ, h1, h2⟩ := exists_family (N := u) hM hF hA hB hd hf hf' (fun j => (hu j).1) fun j => ⟨θ₀ j, (hu j).2⟩
  exact ⟨θ, huN fun j _ => h1 j, h2⟩

theorem isFamily_sum [LocallyCompactSpace X] {M : Sys I X} (hM : M.Top) (hA : ∀ j, IsClopen (A j)) (hB : ∀ j, IsClopen (B j)) :
    IsFamily fun θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j) => M.sum (ofSwaps θ) := by
  refine ⟨fun θ θ' => ?_, fun θ => (hM.sum (top_ofSwaps hA hB θ)).clopen, ?_⟩
  · rintro (i | j) <;> rfl
  · rintro (i | j)
    · exact (hM.cont i).comp continuous_snd
    · exact continuous_eval.comp ((continuous_subtypeVal.comp ((continuous_apply j).comp continuous_fst)).prodMk continuous_snd)

/-- The choices that give a forest are the intersection of countably many open sets. -/
theorem forest_eq_iInter {M : Sys I X} : {θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j) | (M.sum (ofSwaps θ)).Forest} =
    ⋂ n, {θ | (M.sum (ofSwaps θ)).NoCyc n} := by
  ext θ
  simp only [mem_iInter, mem_ofPred_eq, forest_iff]

theorem isOpen_family_noCyc [Finite I] [Finite J] {M : Sys I X} (hM : M.Top) (hA : ∀ j, IsClopen (A j)) (hB : ∀ j, IsClopen (B j)) (n : ℕ) :
    IsOpen {θ : ∀ j, SwapSpace (κ j) (κ' j) (A j) (B j) | (M.sum (ofSwaps θ)).NoCyc n} := (isFamily_sum hM hA hB).isOpen_noCyc n

end Paper11
