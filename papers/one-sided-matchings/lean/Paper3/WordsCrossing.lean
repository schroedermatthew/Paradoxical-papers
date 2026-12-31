import Paper3.WordsBasic

/-!
# Paper 3, §8.4: Signed crossing count (`wordSpectrum_subset_gcd`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Words

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly Theorem1

section WordEquiv

variable {V I : Type*} [TopologicalSpace V]

/-! ### 3. Signed crossing count (`W(G) ⊆ gcd(C(G))ℕ₀`) (§8.4) -/

/-- Signed edge load of a single clopen piece `A ⊆ V₀` pushed along a valid odd-length word `w`:
step `t` (even: side 0 → 1, odd: side 1 → 0) contributes `(-1)^t` on `(y, w[t])` for `y ∈ A_t ∪ A_{t+1}`! -/
def stepSignedLoad (G : ColorGraph V I) (A : Set V) (w : List I) (t : Fin w.length) (x : V) (c : I) : ℤ :=
  let At : Set V := colorWalkEnd G (w.take t.1) '' A
  let ct : I := w.get t
  let sgn : ℤ := if t.1 % 2 = 0 then 1 else -1
  if c = ct then
    (if x ∈ At then sgn else 0) + (if x ∈ G.turn ct '' At then sgn else 0)
  else 0

theorem stepSignedLoad_valid (G : ColorGraph V I) {A : Set V} (_hA0 : A ⊆ G.sideSet false)
    (w : List I) (hval : ∀ a ∈ A, colorWalkValid G w a) (t : Fin w.length) :
    (∀ x c, x ∉ G.active c → stepSignedLoad G A w t x c = 0) ∧
    (∀ x c, x ∈ G.active c → stepSignedLoad G A w t (G.turn c x) c = stepSignedLoad G A w t x c) := by
  let At : Set V := colorWalkEnd G (w.take t.1) '' A
  let ct : I := w.get t
  have hAt_act : ∀ y ∈ At, y ∈ G.active ct := by
    rintro _ ⟨a, haA, rfl⟩
    have hsplit : w = w.take t.1 ++ ct :: w.drop (t.1 + 1) := by
      have h1 := List.take_append_drop t.1 w
      have h2 : w.drop t.1 = ct :: w.drop (t.1 + 1) := List.drop_eq_getElem_cons t.2
      rw [← h2]; exact h1.symm
    have hv := hval a haA
    rw [hsplit, colorWalkValid_append] at hv
    exact hv.2.1
  have hAt_img_act : ∀ y ∈ G.turn ct '' At, y ∈ G.active ct := by
    rintro _ ⟨z, hz, rfl⟩; exact G.stays ct z (hAt_act z hz)
  refine ⟨fun x c hnot => ?_, fun x c hact => ?_⟩
  · dsimp only [stepSignedLoad]
    by_cases hc : c = ct
    · subst hc
      have h1 : x ∉ At := fun h => hnot (hAt_act x h)
      have h2 : x ∉ G.turn ct '' At := fun h => hnot (hAt_img_act x h)
      simp only [At, ct, ↓reduceIte, h1, h2, add_zero]
    · simp only [ct, hc, ↓reduceIte]
  · dsimp only [stepSignedLoad]
    by_cases hc : c = ct
    · subst hc
      have hiff1 : G.turn ct x ∈ At ↔ x ∈ G.turn ct '' At := by
        constructor
        · intro h; exact ⟨G.turn ct x, h, G.invol ct x⟩
        · rintro ⟨z, hz, rfl⟩; rwa [G.invol]
      have hiff2 : G.turn ct x ∈ G.turn ct '' At ↔ x ∈ At := by
        constructor
        · rintro ⟨z, hz, hEq⟩; have := congrArg (G.turn ct) hEq; rw [G.invol, G.invol] at this; rw [← this]; exact hz
        · intro h; exact ⟨x, h, rfl⟩
      simp only [At, ct, ↓reduceIte, hiff1, hiff2]
      ring
    · simp only [ct, hc, ↓reduceIte]

theorem stepSignedLoad_lc [Finite I] (G : ColorGraph V I) {A : Set V} (hAcl : IsClopen A)
    (w : List I) (t : Fin w.length) :
    IsLocallyConstant (stepSignedLoad G A w t) := by
  let At : Set V := colorWalkEnd G (w.take t.1) '' A
  let ct : I := w.get t
  have hAt_cl : IsClopen At :=
    ⟨(colorWalkEnd_homeo G (w.take t.1)).isClosedMap _ hAcl.isClosed,
     (colorWalkEnd_homeo G (w.take t.1)).isOpenMap _ hAcl.isOpen⟩
  have hAt2_cl : IsClopen (G.turn ct '' At) :=
    ⟨(G.turn ct).isClosedMap _ hAt_cl.isClosed, (G.turn ct).isOpenMap _ hAt_cl.isOpen⟩
  apply locallyConstant_pi; intro c
  by_cases hc : c = ct
  · subst hc
    have h1 : IsLocallyConstant (fun x : V => if x ∈ At then (if t.1 % 2 = 0 then (1 : ℤ) else -1) else 0) :=
      locallyConstant_if hAt_cl (.const _) (.const 0)
    have h2 : IsLocallyConstant (fun x : V => if x ∈ G.turn ct '' At then (if t.1 % 2 = 0 then (1 : ℤ) else -1) else 0) :=
      locallyConstant_if hAt2_cl (.const _) (.const 0)
    have hEq : (fun x : V => stepSignedLoad G A w t x ct) =
        (fun p : ℤ × ℤ => p.1 + p.2) ∘ fun x =>
          ((if x ∈ At then (if t.1 % 2 = 0 then (1 : ℤ) else -1) else 0),
           (if x ∈ G.turn ct '' At then (if t.1 % 2 = 0 then (1 : ℤ) else -1) else 0)) := by
      funext x; dsimp only [stepSignedLoad, At, ct, Function.comp_apply]; simp only [↓reduceIte]
    rw [hEq]; exact (h1.prodMk h2).comp _
  · have hEq : (fun x : V => stepSignedLoad G A w t x c) = fun _ => 0 := by
      funext x; change (if c = ct then _ else 0) = 0; simp only [hc, ↓reduceIte]
    rw [hEq]; exact .const 0

/-- Telescoping sum of `stepSignedLoad` over all steps `t : Fin w.length` equals
`1_A(x) + 1_{wordEnd G w '' A}(x)` when `w` has odd length! -/
theorem sum_stepSignedLoad_telescope [Fintype I] (G : ColorGraph V I) (A : Set V)
    (w : List I) (hodd : w.length % 2 = 1) (x : V) :
    (∑ t : Fin w.length, ∑ c : I, stepSignedLoad G A w t x c) =
      (if x ∈ A then (1 : ℤ) else 0) + (if x ∈ colorWalkEnd G w '' A then (1 : ℤ) else 0) := by
  let ind (k : ℕ) : ℤ := if x ∈ colorWalkEnd G (w.take k) '' A then 1 else 0
  have hstep_sum : ∀ t : Fin w.length,
      (∑ c : I, stepSignedLoad G A w t x c) =
        (if t.1 % 2 = 0 then (1 : ℤ) else -1) * (ind t.1 + ind (t.1 + 1)) := fun t => by
    have h1 : (∑ c : I, stepSignedLoad G A w t x c) = stepSignedLoad G A w t x (w.get t) := by
      rw [Finset.sum_eq_single (w.get t)]
      · intro c _ hc; dsimp only [stepSignedLoad]; simp only [hc, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1]
    have htake : colorWalkEnd G (w.take (t.1 + 1)) '' A =
        G.turn (w.get t) '' (colorWalkEnd G (w.take t.1) '' A) := by
      have ht1 : w.take (t.1 + 1) = w.take t.1 ++ [w.get t] := List.take_succ_eq_append_getElem t.2
      rw [ht1]
      ext y; simp only [Set.mem_image, colorWalkEnd_append, colorWalkEnd]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨colorWalkEnd G (w.take t.1) a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    simp only [stepSignedLoad, ↓reduceIte, ind, htake]
    split_ifs <;> ring
  simp_rw [hstep_sum]
  -- General finite telescoping sum for `n` steps:
  have htele : ∀ n : ℕ, n ≤ w.length →
      (∑ i ∈ Finset.range n, (if i % 2 = 0 then (1 : ℤ) else -1) * (ind i + ind (i + 1))) =
        if n = 0 then 0 else ind 0 + (if n % 2 = 1 then ind n else -ind n) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      rw [Finset.sum_range_succ, ih (by omega)]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases hm : (m + 1) % 2 = 0
        · have h2 : (m + 1 + 1) % 2 = 1 := by omega
          simp [hm, h2]
        · have h1 : (m + 1) % 2 = 1 := by omega
          have h2 : (m + 1 + 1) % 2 ≠ 1 := by omega
          simp [h1, h2]; ring
  have hfin : (∑ t : Fin w.length, (if t.1 % 2 = 0 then (1 : ℤ) else -1) * (ind t.1 + ind (t.1 + 1))) =
      ∑ i ∈ Finset.range w.length, (if i % 2 = 0 then (1 : ℤ) else -1) * (ind i + ind (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => (if i % 2 = 0 then (1 : ℤ) else -1) * (ind i + ind (i + 1))) w.length
  rw [hfin, htele w.length le_rfl]
  have hne0 : w.length ≠ 0 := by omega
  have h0 : colorWalkEnd G [] '' A = A := by ext y; simp [colorWalkEnd]
  simp only [hne0, ↓reduceIte, hodd, ind, List.take_zero, List.take_length, h0]

/-- **§8.4 (negative direction)**: For any compact `d`-regular `ColorGraph G` (`d > 0`),
every `k ∈ wordSpectrum G` is divisible by `setGcd G.clopenPerfect`! -/
theorem wordSpectrum_subset_gcd [Fintype I] [CompactSpace V] (G : ColorGraph V I)
    {d : ℕ} (hd : G.Regular d) (_hdpos : 0 < d) :
    ∀ k ∈ wordSpectrum G, setGcd G.clopenPerfect ∣ k := by
  rintro k ⟨wb⟩
  -- Package the locally constant `(word, copy)` on the compact space `G.sideSet false × Fin k`!
  have : CompactSpace (G.sideSet false) := isCompact_iff_compactSpace.mp (G.isClopen_sideSet false).isClosed.isCompact
  let : TopologicalSpace (List I) := ⊥
  have : DiscreteTopology (List I) := ⟨rfl⟩
  let key : G.sideSet false × Fin k → List I × Fin k := fun p => (wb.word p, wb.copy p)
  have hkey_lc : IsLocallyConstant key := wb.word_lc.prodMk wb.copy_lc
  have hrange_fin : (Set.range key).Finite :=
    (isCompact_range ((IsLocallyConstant.iff_continuous _).mp hkey_lc)).finite_of_discrete
  let pieces := hrange_fin.toFinset
  -- For each `(w, r') ∈ pieces` and source copy `r : Fin k`, let `A(w, r', r) ⊆ V₀` be the clopen piece!
  let pieceSet (q : List I × Fin k) (r : Fin k) : Set V :=
    {x : V | ∃ hx : x ∈ G.sideSet false, key (⟨x, hx⟩, r) = q}
  have hpiece_clopen : ∀ q r, IsClopen (pieceSet q r) := fun q r => by
    have hcl : IsClopen {x : G.sideSet false | key (x, r) = q} :=
      ((hkey_lc.comp_continuous (continuous_id.prodMk continuous_const)).isClopen_fiber q)
    have hEq : pieceSet q r = Subtype.val '' {x : G.sideSet false | key (x, r) = q} := by
      ext x; simp [pieceSet, Set.mem_image]
    rw [hEq]
    exact ⟨(G.isClopen_sideSet false).isClosed.isClosedMap_subtypeVal _ hcl.isClosed,
           (G.isClopen_sideSet false).isOpen.isOpenMap_subtypeVal _ hcl.isOpen⟩
  have hpiece_sub0 : ∀ q r, pieceSet q r ⊆ G.sideSet false := fun _ _ _ ⟨hx, _⟩ => hx
  have hpiece_valid : ∀ q r, ∀ x ∈ pieceSet q r, colorWalkValid G q.1 x := by
    rintro q r x ⟨hx, hEq⟩
    have hw : wb.word (⟨x, hx⟩, r) = q.1 := congrArg Prod.fst hEq
    rw [← hw]; exact wb.valid (⟨x, hx⟩, r)
  -- Define total signed load `σ : V → I → ℤ` over all `(q, r) ∈ pieces ×ˢ Finset.univ`!
  let pieceLoad (q : List I × Fin k) (r : Fin k) (x : V) (c : I) : ℤ :=
    ∑ t : Fin q.1.length, stepSignedLoad G (pieceSet q r) q.1 t x c
  let σ (x : V) (c : I) : ℤ := ∑ q ∈ pieces, ∑ r : Fin k, pieceLoad q r x c
  have hσ_off : ∀ x c, x ∉ G.active c → σ x c = 0 := fun x c hn =>
    Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun t _ => (stepSignedLoad_valid G (hpiece_sub0 q r) q.1 (hpiece_valid q r) t).1 x c hn
  have hσ_symm : ∀ x c, x ∈ G.active c → σ (G.turn c x) c = σ x c := fun x c ha =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun t _ => (stepSignedLoad_valid G (hpiece_sub0 q r) q.1 (hpiece_valid q r) t).2 x c ha
  have hσ_lc : IsLocallyConstant σ := by
    have h1 : ∀ q ∈ pieces, ∀ r : Fin k, IsLocallyConstant (pieceLoad q r) := fun q _ r => by
      have hsub : ∀ s : Finset (Fin q.1.length),
          IsLocallyConstant (fun x c => ∑ t ∈ s, stepSignedLoad G (pieceSet q r) q.1 t x c) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact IsLocallyConstant.const (fun _ => 0)
        | insert t s ht ih =>
          have hEq : (fun x c => ∑ u ∈ insert t s, stepSignedLoad G (pieceSet q r) q.1 u x c) =
              (fun p : (I → ℤ) × (I → ℤ) => fun c => p.1 c + p.2 c) ∘
                fun x => (stepSignedLoad G (pieceSet q r) q.1 t x, fun c => ∑ u ∈ s, stepSignedLoad G (pieceSet q r) q.1 u x c) := by
            funext x c; exact Finset.sum_insert ht
          rw [hEq]; exact ((stepSignedLoad_lc G (hpiece_clopen q r) q.1 t).prodMk ih).comp _
      exact hsub Finset.univ
    have h2 : ∀ s : Finset (List I × Fin k), (∀ q ∈ s, q ∈ pieces) →
        IsLocallyConstant (fun x c => ∑ q ∈ s, ∑ r : Fin k, pieceLoad q r x c) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact IsLocallyConstant.const (fun _ => 0)
      | insert q s hq ih =>
        intro hsub
        have hqP : q ∈ pieces := hsub q (Finset.mem_insert_self q s)
        have hinner : IsLocallyConstant (fun x c => ∑ r : Fin k, pieceLoad q r x c) := by
          have hfin : ∀ u : Finset (Fin k), IsLocallyConstant (fun x c => ∑ r ∈ u, pieceLoad q r x c) := by
            intro u; induction u using Finset.induction_on with
            | empty => exact IsLocallyConstant.const (fun _ => 0)
            | insert r u hr ihu =>
              have hEq : (fun x c => ∑ r' ∈ insert r u, pieceLoad q r' x c) =
                  (fun p : (I → ℤ) × (I → ℤ) => fun c => p.1 c + p.2 c) ∘
                    fun x => (pieceLoad q r x, fun c => ∑ r' ∈ u, pieceLoad q r' x c) := by
                funext x c; exact Finset.sum_insert hr
              rw [hEq]; exact ((h1 q hqP r).prodMk ihu).comp _
          exact hfin Finset.univ
        have hEq : (fun x c => ∑ q' ∈ insert q s, ∑ r : Fin k, pieceLoad q' r x c) =
            (fun p : (I → ℤ) × (I → ℤ) => fun c => p.1 c + p.2 c) ∘
              fun x => (fun c => ∑ r : Fin k, pieceLoad q r x c, fun c => ∑ q' ∈ s, ∑ r : Fin k, pieceLoad q' r x c) := by
          funext x c; exact Finset.sum_insert hq
        rw [hEq]; exact (hinner.prodMk (ih fun q' hq' => hsub q' (Finset.mem_insert_of_mem hq'))).comp _
    exact h2 pieces fun _ h => h
  -- Compute `∑ c, σ x c = (k : ℤ)` at EVERY vertex `x : V`!
  have hσ_sum : ∀ x : V, ∑ c : I, σ x c = (k : ℤ) := by
    intro x
    have hpiece_sum : ∀ q ∈ pieces, ∀ r : Fin k,
        ∑ c : I, pieceLoad q r x c =
          (if x ∈ pieceSet q r then (1 : ℤ) else 0) + (if x ∈ colorWalkEnd G q.1 '' pieceSet q r then (1 : ℤ) else 0) := by
      intro q hq r
      have hq_range : q ∈ Set.range key := hrange_fin.mem_toFinset.mp hq
      rcases hq_range with ⟨p0, hp0⟩
      have hodd : q.1.length % 2 = 1 := by
        have hs0 : G.side p0.1.1 = false := p0.1.2
        have hs1 : G.side (colorWalkEnd G (wb.word p0) p0.1.1) = true := wb.side_end p0
        have he := colorWalkEnd_side G (wb.word p0) p0.1.1 (wb.valid p0)
        rw [hs0, hs1] at he
        have hw : wb.word p0 = q.1 := congrArg Prod.fst hp0
        rw [hw] at he
        by_contra hne
        have h0 : q.1.length % 2 = 0 := by omega
        simp [h0] at he
      simp only [pieceLoad]
      rw [Finset.sum_comm]
      convert sum_stepSignedLoad_telescope G (pieceSet q r) q.1 hodd x
    have hswap : ∑ c : I, σ x c = ∑ q ∈ pieces, ∑ r : Fin k, ∑ c : I, pieceLoad q r x c := by
      simp only [σ]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
    rw [hswap]
    have hrew : (∑ q ∈ pieces, ∑ r : Fin k, ∑ c : I, pieceLoad q r x c) =
        (∑ r : Fin k, ∑ q ∈ pieces, if x ∈ pieceSet q r then (1 : ℤ) else 0) +
        (∑ q ∈ pieces, ∑ r : Fin k, if x ∈ colorWalkEnd G q.1 '' pieceSet q r then (1 : ℤ) else 0) := by
      have h1 : (∑ r : Fin k, ∑ q ∈ pieces, if x ∈ pieceSet q r then (1 : ℤ) else 0) =
          ∑ q ∈ pieces, ∑ r : Fin k, if x ∈ pieceSet q r then (1 : ℤ) else 0 := Finset.sum_comm
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => hpiece_sum q hq r
    rw [hrew]
    by_cases hs : G.side x = false
    · -- `x ∈ V₀`: first sum = `k` (each `r` hits unique `q = key (x, r)`), second sum = `0` (all images in `V₁`)!
      have hx0 : x ∈ G.sideSet false := hs
      have h1 : (∑ r : Fin k, ∑ q ∈ pieces, if x ∈ pieceSet q r then (1 : ℤ) else 0) = (k : ℤ) := by
        have hrow : ∀ r : Fin k, (∑ q ∈ pieces, if x ∈ pieceSet q r then (1 : ℤ) else 0) = 1 := fun r => by
          rw [Finset.sum_eq_single (key (⟨x, hs⟩, r))]
          · simp [pieceSet, hx0]
          · intro q _ hne; simp only [pieceSet, Set.mem_ofPred_eq]
            have hnot : ¬ ∃ hx : x ∈ G.sideSet false, key (⟨x, hx⟩, r) = q := by
              rintro ⟨_, hEq⟩; exact hne hEq.symm
            simp [hnot]
          · intro hnot; exact (hnot (hrange_fin.mem_toFinset.mpr ⟨_, rfl⟩)).elim
        simp [hrow]
      have h2 : (∑ q ∈ pieces, ∑ r : Fin k, if x ∈ colorWalkEnd G q.1 '' pieceSet q r then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
        have hnot : x ∉ colorWalkEnd G q.1 '' pieceSet q r := by
          rintro ⟨a, ⟨ha0, hEq⟩, rfl⟩
          have hw : wb.word (⟨a, ha0⟩, r) = q.1 := congrArg Prod.fst hEq
          have h1 := wb.side_end (⟨a, ha0⟩, r)
          rw [hw, hs] at h1; cases h1
        simp [hnot]
      rw [h1, h2, add_zero]
    · -- `x ∈ V₁`: first sum = `0` (no `pieceSet q r` contains `x`), second sum = `k` (each `r'` has unique preimage under `wb.bij`)!
      have hs1 : G.side x = true := by cases h : G.side x <;> simp_all
      have h1 : (∑ r : Fin k, ∑ q ∈ pieces, if x ∈ pieceSet q r then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => by
          have hnot : x ∉ pieceSet q r := fun ⟨hx0, _⟩ => hs hx0
          simp [hnot]
      have h2 : (∑ q ∈ pieces, ∑ r : Fin k, if x ∈ colorWalkEnd G q.1 '' pieceSet q r then (1 : ℤ) else 0) = (k : ℤ) := by
        let bijF : G.sideSet false × Fin k ≃ G.sideSet true × Fin k := Equiv.ofBijective _ wb.bij
        have hcard : (∑ q ∈ pieces, ∑ r : Fin k, if x ∈ colorWalkEnd G q.1 '' pieceSet q r then (1 : ℤ) else 0) =
            ∑ r' : Fin k, (1 : ℤ) := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij_ne_zero (fun p _ _ => p.1.2)
            (fun _ _ _ => Finset.mem_univ _) ?_ ?_
            (fun p _ hne => by
              have hm : x ∈ colorWalkEnd G p.1.1 '' pieceSet p.1 p.2 := by by_contra h; simp [h] at hne
              simp [hm])
          · rintro ⟨q₁, r₁⟩ _ hne1 ⟨q₂, r₂⟩ _ hne2 hr'
            have hm1 : x ∈ colorWalkEnd G q₁.1 '' pieceSet q₁ r₁ := by by_contra h; simp [h] at hne1
            have hm2 : x ∈ colorWalkEnd G q₂.1 '' pieceSet q₂ r₂ := by by_contra h; simp [h] at hne2
            rcases hm1 with ⟨a₁, ⟨ha₁, hEq₁⟩, hEnd₁⟩
            rcases hm2 with ⟨a₂, ⟨ha₂, hEq₂⟩, hEnd₂⟩
            have hw₁ : wb.word (⟨a₁, ha₁⟩, r₁) = q₁.1 := congrArg Prod.fst hEq₁
            have hc₁ : wb.copy (⟨a₁, ha₁⟩, r₁) = q₁.2 := congrArg Prod.snd hEq₁
            have hw₂ : wb.word (⟨a₂, ha₂⟩, r₂) = q₂.1 := congrArg Prod.fst hEq₂
            have hc₂ : wb.copy (⟨a₂, ha₂⟩, r₂) = q₂.2 := congrArg Prod.snd hEq₂
            have hF1 : bijF (⟨a₁, ha₁⟩, r₁) = (⟨x, hs1⟩, q₁.2) :=
              Prod.ext (Subtype.ext (by change colorWalkEnd G (wb.word _) a₁ = x; rw [hw₁]; exact hEnd₁)) hc₁
            have hF2 : bijF (⟨a₂, ha₂⟩, r₂) = (⟨x, hs1⟩, q₂.2) :=
              Prod.ext (Subtype.ext (by change colorWalkEnd G (wb.word _) a₂ = x; rw [hw₂]; exact hEnd₂)) hc₂
            have hF : bijF (⟨a₁, ha₁⟩, r₁) = bijF (⟨a₂, ha₂⟩, r₂) := by rw [hF1, hF2, hr']
            have hinj := bijF.injective hF
            have hr12 : r₁ = r₂ := congrArg Prod.snd hinj
            have ha12 : (⟨a₁, ha₁⟩ : G.sideSet false) = ⟨a₂, ha₂⟩ := congrArg Prod.fst hinj
            have hq12 : q₁ = q₂ := hEq₁.symm.trans (by rw [ha12, hr12]; exact hEq₂)
            exact Prod.ext hq12 hr12
          · intro r' _ _
            let p := bijF.symm (⟨x, hs1⟩, r')
            have hp : bijF p = (⟨x, hs1⟩, r') := bijF.apply_symm_apply _
            have hqP : key p ∈ pieces := hrange_fin.mem_toFinset.mpr ⟨p, rfl⟩
            have hmem : x ∈ colorWalkEnd G (key p).1 '' pieceSet (key p) p.2 := by
              refine ⟨p.1.1, ⟨p.1.2, rfl⟩, ?_⟩
              exact congrArg (fun z : G.sideSet true × Fin k => z.1.1) hp
            refine ⟨(key p, p.2), Finset.mem_product.mpr ⟨hqP, Finset.mem_univ _⟩,
              by simp [hmem], congrArg Prod.snd hp⟩
        rw [hcard]; simp
      rw [h1, h2, zero_add]
  -- Bound `σ` below by `-N` (since `σ` is locally constant on compact `V`, or directly by `pieces.card * k * maxLen`)!
  let N : ℕ := ∑ q ∈ pieces, k * (2 * q.1.length)
  have hσ_lb : ∀ x c, -(N : ℤ) ≤ σ x c := fun x c => by
    have hstep_lb : ∀ (A : Set V) (w : List I) (t : Fin w.length), (-2 : ℤ) ≤ stepSignedLoad G A w t x c := fun A w t => by
      dsimp only [stepSignedLoad]; split_ifs <;> omega
    have hpiece_lb : ∀ q r, -((2 * q.1.length : ℕ) : ℤ) ≤ pieceLoad q r x c := fun q r => by
      calc -((2 * q.1.length : ℕ) : ℤ)
          = ∑ _t : Fin q.1.length, (-2 : ℤ) := by simp; ring
        _ ≤ ∑ t : Fin q.1.length, stepSignedLoad G (pieceSet q r) q.1 t x c :=
            Finset.sum_le_sum fun t _ => hstep_lb _ _ t
    calc -(N : ℤ) = ∑ q ∈ pieces, ∑ _r : Fin k, -((2 * q.1.length : ℕ) : ℤ) := by
            simp only [N, Nat.cast_sum, Nat.cast_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ σ x c := Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => hpiece_lb q r
  -- Shifted nonnegative load `ℓ x c := if x ∈ G.active c then (σ x c + N).toNat else 0` gives `k + N * d ∈ C(G)`!
  let ℓ : V → I → ℕ := fun x c => if x ∈ G.active c then (σ x c + (N : ℤ)).toNat else 0
  have hℓ_mem : k + N * d ∈ G.clopenPerfect := by
    rw [G.mem_clopenPerfect_iff_load]
    refine ⟨ℓ, ⟨⟨fun x c hn => by simp [ℓ, hn], fun x c ha => by simp [ℓ, ha, G.stays c x ha, hσ_symm x c ha]⟩, fun x => ?_⟩, ?_⟩
    · have hZ : ((∑ c : I, ℓ x c : ℕ) : ℤ) = ((k + N * d : ℕ) : ℤ) := by
        push_cast
        have hterm : ∀ c : I, (ℓ x c : ℤ) = σ x c + (G.unitLoad x c : ℤ) * (N : ℤ) := fun c => by
          by_cases ha : x ∈ G.active c
          · have hnn : 0 ≤ σ x c + (N : ℤ) := by linarith [hσ_lb x c]
            simp only [ℓ, ha, ↓reduceIte, ColorGraph.unitLoad, Nat.cast_one, one_mul, Int.toNat_of_nonneg hnn]
          · simp [ℓ, ha, ColorGraph.unitLoad, hσ_off x c ha]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hσ_sum x]
        have hu : (∑ c : I, (G.unitLoad x c : ℤ)) = (d : ℤ) := by
          exact_mod_cast G.sum_unitLoad_eq hd x
        rw [hu]; ring
      exact_mod_cast hZ
    · apply locallyConstant_pi; intro c
      exact locallyConstant_if (G.active_clopen c) (hσ_lc.comp fun f => (f c + (N : ℤ)).toNat) (.const 0)
  have hd_mem : d ∈ G.clopenPerfect := G.degree_mem_clopenPerfect hd
  have h1 : setGcd G.clopenPerfect ∣ k + N * d := setGcd_dvd hℓ_mem
  have h2 : setGcd G.clopenPerfect ∣ N * d := dvd_mul_of_dvd_right (setGcd_dvd hd_mem) N
  exact (Nat.dvd_add_left h2).mp h1


end WordEquiv
end Words
end Paper3
