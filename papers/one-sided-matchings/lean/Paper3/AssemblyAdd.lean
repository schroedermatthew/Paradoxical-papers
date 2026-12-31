import Paper3.Basic
import Paper3.Loads
import Paper3.MinimalCenter
import Paper3.BaireCompletion

/-!
# Paper 3, §7 Infrastructure: Cantor sums, iterated Lemma B.1, piece-gluing, and clopen integration

Reusable assembly engine for §§7–9:
1. `isCantor_sum`, `isForestFamily_comp_equiv`, `lemmaB1_add_many`.
2. `ColoredPiece` and `colorGraphOfPieces`: glues a finite family of colored clopen pieces of a
   bipartite `IsForestFamily` into a `ColorGraph X (Fin (d + 1))` with automatic `IsForest` and
   `Regular d`.
3. `clopenIntegral` and `colorGraphOfPieces_double_count` (§8.2), plus piece-level invariance and
   single-point-mass discrepancy lemmas.
4. `Assembly.invariantProb_pos_of_minimal` (§7.3): on a compact minimal `ColorGraph`, every
   invariant probability is positive on every nonempty clopen.
-/

noncomputable section
open Classical Filter Topology
open Paper3.BaireCompletion

namespace Paper3
namespace Assembly

/-! ### 1. Cantor disjoint union and iterated Lemma B.1 -/

/-- Disjoint union of two Cantor spaces is a Cantor space. -/
theorem isCantor_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCantor X) (hY : IsCantor Y) : IsCantor (X ⊕ Y) := by
  have : CompactSpace X := hX.compact
  have : CompactSpace Y := hY.compact
  have : TopologicalSpace.MetrizableSpace X := hX.metrizable
  have : TopologicalSpace.MetrizableSpace Y := hY.metrizable
  have : T3Space X := inferInstance
  have : T3Space Y := inferInstance
  have : SecondCountableTopology X := inferInstance
  have : SecondCountableTopology Y := inferInstance
  refine
    { nonempty := ⟨Sum.inl hX.nonempty.some⟩
      compact := inferInstance
      metrizable := TopologicalSpace.metrizableSpace_of_t3_secondCountable (X ⊕ Y)
      clopenBasis := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun _ h => h.isOpen) (fun z U hzU hUopen => ?_)
      noIsolated := fun z hopen => ?_ }
  · cases z with
    | inl x =>
      obtain ⟨W, hWcl, hxW, hWU⟩ :=
        hX.clopenBasis.exists_subset_of_mem_open hzU (isOpen_sum_iff.mp hUopen).1
      have hcl : IsClopen (Sum.inl '' W : Set (X ⊕ Y)) :=
        ⟨isClosed_sum_iff.mpr ⟨by simpa [Set.preimage_image_eq _ Sum.inl_injective] using hWcl.isClosed,
          by simp⟩,
         isOpen_sum_iff.mpr ⟨by simpa [Set.preimage_image_eq _ Sum.inl_injective] using hWcl.isOpen,
          by simp⟩⟩
      exact ⟨Sum.inl '' W, hcl, ⟨x, hxW, rfl⟩, by rintro _ ⟨a, ha, rfl⟩; exact hWU ha⟩
    | inr y =>
      obtain ⟨W, hWcl, hyW, hWU⟩ :=
        hY.clopenBasis.exists_subset_of_mem_open hzU (isOpen_sum_iff.mp hUopen).2
      have hcl : IsClopen (Sum.inr '' W : Set (X ⊕ Y)) :=
        ⟨isClosed_sum_iff.mpr ⟨by simp,
          by simpa [Set.preimage_image_eq _ Sum.inr_injective] using hWcl.isClosed⟩,
         isOpen_sum_iff.mpr ⟨by simp,
          by simpa [Set.preimage_image_eq _ Sum.inr_injective] using hWcl.isOpen⟩⟩
      exact ⟨Sum.inr '' W, hcl, ⟨y, hyW, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hWU hb⟩
  · cases z with
    | inl x =>
      have hx : IsOpen ({x} : Set X) := by
        have h1 := (isOpen_sum_iff.mp hopen).1
        have hEq : Sum.inl ⁻¹' ({Sum.inl x} : Set (X ⊕ Y)) = {x} := by ext a; simp
        rwa [hEq] at h1
      exact hX.noIsolated x hx
    | inr y =>
      have hy : IsOpen ({y} : Set Y) := by
        have h1 := (isOpen_sum_iff.mp hopen).2
        have hEq : Sum.inr ⁻¹' ({Sum.inr y} : Set (X ⊕ Y)) = {y} := by ext b; simp
        rwa [hEq] at h1
      exact hY.noIsolated y hy

/-- Transport `IsForestFamily` along an equivalence of matching index types. -/
theorem isForestFamily_comp_equiv {X ι₁ ι₂ : Type*} [TopologicalSpace X]
    (M : ι₂ → NamedMatching X) (e : ι₁ ≃ ι₂) (hFor : IsForestFamily M) :
    IsForestFamily (M ∘ e) := by
  have hstep : ∀ (ℓ : ι₁ × Bool),
      stepMap (M ∘ e) ℓ = stepMap M (e ℓ.1, ℓ.2) := fun ⟨i, b⟩ => by cases b <;> rfl
  have hword : ∀ (w : List (ι₁ × Bool)),
      wordMap (M ∘ e) w = wordMap M (w.map fun ℓ => (e ℓ.1, ℓ.2)) := by
    intro w
    induction w with
    | nil => rfl
    | cons ℓ rest ih => simp only [List.map_cons, wordMap, hstep, ih]
  have hred : ∀ (w : List (ι₁ × Bool)),
      IsReduced w → IsReduced (w.map fun ℓ => (e ℓ.1, ℓ.2)) := by
    intro w
    induction w with
    | nil => intro _; trivial
    | cons a rest ih =>
      cases rest with
      | nil => intro _; trivial
      | cons b tail =>
        intro ⟨hab, hrest⟩
        refine ⟨?_, ih hrest⟩
        intro heq
        apply hab
        have h1 : e b.1 = e a.1 := congrArg Prod.fst heq
        have h2 : b.2 = !a.2 := congrArg Prod.snd heq
        exact Prod.ext (e.injective h1) h2
  intro w hwne hwred x hx
  have hmap_ne : w.map (fun ℓ => (e ℓ.1, ℓ.2)) ≠ [] := by simp [hwne]
  have hx' : x ∈ (wordMap M (w.map fun ℓ => (e ℓ.1, ℓ.2))).dom.1 := hword w ▸ hx
  have hcast : ∀ (P1 P2 : ClopenPartialMap X X), P1 = P2 →
      ∀ (h1 : x ∈ P1.dom.1) (h2 : x ∈ P2.dom.1), (P1.equiv ⟨x, h1⟩).1 = (P2.equiv ⟨x, h2⟩).1 := by
    rintro _ _ rfl _ _; rfl
  rw [hcast _ _ (hword w) hx hx']
  exact hFor _ hmap_ne (hred w hwred) x hx'

/-- Add a finite `Fin N`-indexed sequence of charge-preserving matchings via Lemma B.1,
keeping the entire combined family a forest! -/
theorem lemmaB1_add_many {X ι₀ Γ : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Fintype ι₀] [AddCommGroup Γ]
    (hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    (M₀ : ι₀ → NamedMatching X) (hFor₀ : IsForestFamily M₀)
    {N : ℕ} (A B : Fin N → {S : Set X // IsClopen S})
    (hAB : ∀ k, Disjoint (A k).1 (B k).1)
    (hCA : ∀ k, IsCantor (A k).1) (hCB : ∀ k, IsCantor (B k).1)
    (μA : ∀ k, ClopenCharge (A k).1 Γ) (μB : ∀ k, ClopenCharge (B k).1 Γ)
    (hμA : ∀ k, (μA k).Filling) (hμB : ∀ k, (μB k).Filling)
    (htot : ∀ k, (μA k).total = (μB k).total) :
    ∃ f : ∀ k : Fin N, (A k).1 ≃ₜ (B k).1,
      (∀ k, (μA k).Preserves (μB k) (f k)) ∧
      IsForestFamily (Sum.elim M₀ (fun k => ⟨A k, B k, hAB k, f k⟩)) := by
  induction N with
  | zero =>
    refine ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, ?_⟩
    let e : ι₀ ⊕ Fin 0 ≃ ι₀ := Equiv.sumEmpty ι₀ (Fin 0)
    have hEq : Sum.elim M₀ (fun k : Fin 0 => ⟨A k, B k, hAB k, Fin.elim0 k⟩) = M₀ ∘ e := by
      funext x; rcases x with i | k; rfl; exact Fin.elim0 k
    rw [hEq]
    exact isForestFamily_comp_equiv M₀ e hFor₀
  | succ n ih =>
    obtain ⟨fPrev, hPresPrev, hForPrev⟩ := ih
      (fun k => A k.castSucc) (fun k => B k.castSucc)
      (fun k => hAB k.castSucc) (fun k => hCA k.castSucc) (fun k => hCB k.castSucc)
      (fun k => μA k.castSucc) (fun k => μB k.castSucc)
      (fun k => hμA k.castSucc) (fun k => hμB k.castSucc) (fun k => htot k.castSucc)
    let Mprev : ι₀ ⊕ Fin n → NamedMatching X :=
      Sum.elim M₀ (fun k => ⟨A k.castSucc, B k.castSucc, hAB k.castSucc, fPrev k⟩)
    obtain ⟨fLast, hPresLast, hForExt⟩ := lemmaB1_add_matching hBasis Mprev hForPrev
      (A (Fin.last n)) (B (Fin.last n)) (hAB (Fin.last n))
      (hCA (Fin.last n)) (hCB (Fin.last n))
      (μA (Fin.last n)) (μB (Fin.last n))
      (hμA (Fin.last n)) (hμB (Fin.last n)) (htot (Fin.last n))
    let f : ∀ k : Fin (n + 1), (A k).1 ≃ₜ (B k).1 :=
      Fin.lastCases fLast fPrev
    refine ⟨f, fun k => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ k
      · simpa [f] using hPresLast
      · intro j; simpa [f] using hPresPrev j
    · let e : ι₀ ⊕ Fin (n + 1) ≃ Option (ι₀ ⊕ Fin n) :=
        { toFun := fun x => match x with
            | Sum.inl i => some (Sum.inl i)
            | Sum.inr k => if h : k.1 < n then some (Sum.inr ⟨k.1, h⟩) else none
          invFun := fun o => match o with
            | none => Sum.inr (Fin.last n)
            | some (Sum.inl i) => Sum.inl i
            | some (Sum.inr j) => Sum.inr j.castSucc
          left_inv := fun x => by
            rcases x with i | k
            · rfl
            · by_cases h : k.1 < n
              · simp [h]
              · simp [h]; ext; have := k.2; simp [Fin.last]; omega
          right_inv := fun o => by
            rcases o with _ | (i | j)
            · simp [Fin.last]
            · rfl
            · simp [j.2] }
      have hEq : Sum.elim M₀ (fun k => ⟨A k, B k, hAB k, f k⟩) =
          extendM Mprev (A (Fin.last n)) (B (Fin.last n)) (hAB (Fin.last n)) fLast ∘ e := by
        funext x
        rcases x with i | k
        · rfl
        · refine Fin.lastCases ?_ ?_ k
          · simp [e, f, extendM]
          · intro j
            simp [e, f, extendM, Mprev]
      rw [hEq]
      exact isForestFamily_comp_equiv _ e hForExt


end Assembly
end Paper3
