import Paper11.OneCell

/-!
# Paper 11: separation of small cells (proof of Lemma 5)

Suppose that a swap `τ` is added to a system under the name `i`, and that the graph has no closed reduced walk of length at most `m + 1`. At a
point `a ∈ A` no reduced walk of length at most `m` that neither starts nor ends with the new matching has both ends in `{a, τ a}`. This persists
for a small neighborhood of `a` and for all swaps near `τ`, because the space is compact.
-/

namespace Paper11

open Set Function TopologicalSpace

namespace Sys

variable {I X : Type*} {M : Sys I X} {i : I}

/-- Making a matching smaller creates no cycles. -/
theorem NoCyc.set_mono {n : ℕ} {s s' : Set X} {t t' : X → X} {h : IsInv s t} (h' : IsInv s' t') (hn : (M.set i h).NoCyc n) (hs : s' ⊆ s)
    (ht : ∀ x ∈ s', t' x = t x) : (M.set i h').NoCyc n := by
  refine hn.merge id fun j x hx => ⟨j, rfl, ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [set_act_self] at hx
    rw [set_act_self, set_t_self, set_t_self]
    exact ⟨hs hx, (ht x hx).symm⟩
  · rw [set_act_of_ne h' hj] at hx
    rw [set_act_of_ne h hj, set_t_of_ne h hj, set_t_of_ne h' hj]
    exact ⟨hx, rfl⟩

/-- One more name without edges. -/
def option (M : Sys I X) : Sys (Option I) X where
  act o := o.elim ∅ M.act
  t o := o.elim id M.t
  inv o := by
    cases o with
    | none => exact isInv_empty
    | some i => exact M.inv i

theorem NoCyc.option {n : ℕ} (h : M.NoCyc n) : M.option.NoCyc n := h.merge some fun o x hx => by
  cases o with
  | none => exact absurd hx (notMem_empty x)
  | some i => exact ⟨i, rfl, hx, rfl⟩

theorem red_between {a : I} {w : List I} (hw : Red w) (hne : w ≠ []) (ha : a ∉ w) : Red (a :: (w ++ [a])) := by
  refine List.isChain_cons.2 ⟨fun b hb e => ?_, List.isChain_append.2 ⟨hw, List.isChain_singleton a, fun b hb c hc e => ?_⟩⟩
  · rw [List.head?_append_of_ne_nil _ hne] at hb
    exact ha (e ▸ List.mem_of_mem_head? hb)
  · rw [List.head?_cons, Option.mem_some_iff] at hc
    exact ha (hc ▸ e ▸ List.mem_of_mem_getLast? hb)

variable [TopologicalSpace X]

theorem Top.option (h : M.Top) : M.option.Top := by
  constructor
  · rintro (_ | i)
    · exact isClopen_empty
    · exact h.clopen i
  · rintro (_ | i)
    · exact continuous_id
    · exact h.cont i

variable {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ] {κ κ' : Charge X (F × Γ)} {A B : Set X}

/-- The system in which the matching with the name `i` is the swap `τ`. -/
noncomputable def put (M : Sys I X) (i : I) (τ : SwapSpace κ κ' A B) : Sys I X := M.set i τ.2.1.isInv

theorem isFamily_put [LocallyCompactSpace X] (hM : M.Top) (i : I) (hA : IsClopen A) (hB : IsClopen B) :
    IsFamily fun τ : SwapSpace κ κ' A B => M.put i τ := by
  refine ⟨fun θ θ' j => ?_, fun θ => (hM.set θ.2.1.isInv (hA.union hB) θ.1.continuous).clopen, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj; exact (set_act_self θ.2.1.isInv).trans (set_act_self θ'.2.1.isInv).symm
    · exact (set_act_of_ne θ.2.1.isInv hj).trans (set_act_of_ne θ'.2.1.isInv hj).symm
  · by_cases hj : j = i
    · subst hj
      have h1 : (fun p : SwapSpace κ κ' A B × X => (M.put j p.1).t j p.2) = fun p => p.1.1 p.2 := funext fun p =>
        congrFun (set_t_self p.1.2.1.isInv) p.2
      rw [h1]
      exact continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    · have h1 : (fun p : SwapSpace κ κ' A B × X => (M.put i p.1).t j p.2) = fun p => M.t j p.2 := funext fun p =>
        congrFun (set_t_of_ne p.1.2.1.isInv hj) p.2
      rw [h1]
      exact (hM.cont j).comp continuous_snd

theorem mem_put {τ : SwapSpace κ κ' A B} {x : X} : x ∈ (M.put i τ).act i ↔ x ∈ A ∪ B := by rw [put, set_act_self]

theorem put_t (τ : SwapSpace κ κ' A B) (x : X) : (M.put i τ).t i x = τ.1 x := congrFun (set_t_self τ.2.1.isInv) x

/-- If there are no short cycles, then short walks that neither start nor end with the new matching do not join the two ends of a new edge, and
they are not closed there. -/
theorem sep_point {τ : SwapSpace κ κ' A B} {m : ℕ} (h : (M.put i τ).NoCyc (m + 1)) {a : X} (ha : a ∈ A ∪ B) {w : List I} (hl : w.length ≤ m)
    (hr : Red (i :: (w ++ [i]))) (hw : (M.put i τ).Ok w a) : (M.put i τ).go w a ≠ a ∧ (M.put i τ).go w a ≠ τ.1 a := by
  have hne : w ≠ [] := by
    rintro rfl
    exact (red_cons_cons.1 hr).1 rfl
  refine ⟨h w hne (by omega) (Red.left hr.of_cons) a hw, fun e => ?_⟩
  refine h (w ++ [i]) (by simp) (by simpa using hl) hr.of_cons a (ok_append.2 ⟨hw, ?_, trivial⟩) ?_
  · rw [e, mem_put]; exact τ.2.1.mem ha
  · rw [go_append, e, go_cons, put_t, τ.2.1.invol]; rfl

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]

/-- The separation in `sep_point` persists for nearby points and nearby swaps. -/
theorem sep_local [Finite I] (hM : M.Top) (hA : IsClopen A) (hB : IsClopen B) {τ : SwapSpace κ κ' A B} {m : ℕ}
    (h : (M.put i τ).NoCyc (m + 1)) {a : X} (ha : a ∈ A) : ∃ O, IsOpen O ∧ a ∈ O ∧ ∃ N ∈ nhds τ, ∀ θ ∈ N, ∀ w : List I, w.length ≤ m →
      Red (i :: (w ++ [i])) → ∀ x ∈ O ∪ τ.1 ⁻¹' O, (M.put i θ).Ok w x → (M.put i θ).go w x ∉ O ∪ τ.1 ⁻¹' O := by
  have hfam := isFamily_put (κ := κ) (κ' := κ') hM i hA hB
  let e : Bool → X → X := fun b => bif b then τ.1 else id
  have he : ∀ b, Continuous (e b) := by rintro (_ | _); exacts [continuous_id, τ.1.continuous]
  have h1 : ∀ᶠ q : SwapSpace κ κ' A B × X × X in nhds (τ, a, a), ∀ w ∈ {w : List I | w.length ≤ m}, ∀ b b' : Bool, Red (i :: (w ++ [i])) →
      ¬((M.put i q.1).Ok w (e b q.2.1) ∧ (M.put i q.1).go w (e b q.2.1) = e b' q.2.2) := by
    refine (Filter.eventually_all_finite (finite_words m)).2 fun w hw => Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun b' => ?_
    by_cases hr : Red (i :: (w ++ [i]))
    swap
    · exact Filter.Eventually.of_forall fun q h' => absurd h' hr
    have h2 : IsClosed {q : SwapSpace κ κ' A B × X × X | (M.put i q.1).Ok w (e b q.2.1) ∧ (M.put i q.1).go w (e b q.2.1) = e b' q.2.2} := by
      have h3 : Continuous fun q : SwapSpace κ κ' A B × X × X => (q.1, e b q.2.1) :=
        continuous_fst.prodMk ((he b).comp (continuous_fst.comp continuous_snd))
      exact ((hfam.isClosed_ok w).preimage h3).inter
        (isClosed_eq ((hfam.continuous_go w).comp h3) ((he b').comp (continuous_snd.comp continuous_snd)))
    have h6 : e b a ∈ A ∪ B := by
      cases b
      · exact Or.inl ha
      · exact Or.inr (τ.2.1.left a ha)
    have h7 : (τ, a, a) ∉ {q : SwapSpace κ κ' A B × X × X | (M.put i q.1).Ok w (e b q.2.1) ∧ (M.put i q.1).go w (e b q.2.1) = e b' q.2.2} := by
      rintro ⟨h4, h5⟩
      obtain ⟨h7, h8⟩ := sep_point h h6 hw hr h4
      cases b <;> cases b'
      · exact h7 h5
      · exact h8 h5
      · exact h8 (by rw [h5]; exact (τ.2.1.invol a).symm)
      · exact h7 h5
    filter_upwards [h2.isOpen_compl.mem_nhds h7] with q hq _ using hq
  obtain ⟨N, hN, T, hT, hNT⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 hT
  obtain ⟨O, hOs, hOo, haO⟩ := mem_nhds_iff.1 (Filter.inter_mem hO₁ hO₂)
  have h9 : ∀ x ∈ O ∪ τ.1 ⁻¹' O, ∃ b, ∃ y ∈ O, e b y = x := by
    rintro x (hx | hx)
    · exact ⟨false, x, hx, rfl⟩
    · exact ⟨true, τ.1 x, hx, τ.2.1.invol x⟩
  refine ⟨O, hOo, haO, N, hN, fun θ hθ w hw hr x hx hok hgo => ?_⟩
  obtain ⟨b, y, hy, rfl⟩ := h9 x hx
  obtain ⟨b', y', hy', he'⟩ := h9 _ hgo
  exact hNT (mk_mem_prod hθ (hO (mk_mem_prod (hOs hy).1 (hOs hy').2))) w hw b b' hr ⟨hok, he'.symm⟩

end Sys

end Paper11
