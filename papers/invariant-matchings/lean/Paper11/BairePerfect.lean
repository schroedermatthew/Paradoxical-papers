import Paper11.ClopenLoads
import Paper11.PieceMatchings
import Paper11.ThreeZones

/-!
# Paper 11: the regularity of the matchings (Section 13.2)

If the loads of the two sides are locally constant on countably many pieces that are countable unions of closed sets, and if the edges with positive load stay in a piece,
then the combined matching of Section 2.1 is a perfect matching of Baire class one.
-/

namespace Paper11

open Set Paper3 Filter Topology ColorGraph

theorem isFSigma_iInter {V ι : Type*} [TopologicalSpace V] [Finite ι] {S : ι → Set V} (h : ∀ i, IsFSigma (S i)) : IsFSigma (⋂ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, IsFSigma (⋂ i ∈ s, S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isFSigma_univ
    | insert a s _ ih => rw [Finset.set_biInter_insert]; exact (h a).inter ih
  simpa using h1 Finset.univ

section Fibers

variable {V I J : Type*} [TopologicalSpace V] [SecondCountableTopology V] {G : ColorGraph V I} {k : ℕ} {f g : Inst V I k}

/-- The fibers of the combination in one piece. -/
theorem fsigma_combine {E : Set V} (hb : TopologicalSpace.IsTopologicalBasis {U : Set V | IsClopen U}) (hE : IsFSigma E) (hf : RelLC E f) (hg : RelLC E g)
    (sf : Stays G E f) (sg : Stays G E g) (v : Fin k → Option (I × Fin k)) : IsFSigma (E ∩ combine G f g ⁻¹' {v}) := by
  classical
  have h1 : ∀ r : Fin k, ∃ O, IsOpen O ∧ ∀ x ∈ E, (if G.side x = false then InStar G f g x r else InImage G f g x r) ↔ x ∈ O := fun r => by
    obtain ⟨O₁, hO₁, h₁⟩ := open_inStar hf hg sf sg r
    obtain ⟨O₂, hO₂, h₂⟩ := open_inImage hf hg sf sg r
    refine ⟨(G.sideSet false ∩ O₁) ∪ (G.sideSet true ∩ O₂), ((G.isClopen_sideSet _).2.inter hO₁).union ((G.isClopen_sideSet _).2.inter hO₂), fun x hx => ?_⟩
    have h3 : InStar G f g x r ↔ x ∈ O₁ := by have h4 := Set.ext_iff.1 h₁ x; simpa only [mem_inter_iff, hx, true_and, mem_ofPred_eq] using h4
    have h5 : InImage G f g x r ↔ x ∈ O₂ := by have h4 := Set.ext_iff.1 h₂ x; simpa only [mem_inter_iff, hx, true_and, mem_ofPred_eq] using h4
    have h6 : ∀ s, x ∈ G.sideSet s ↔ G.side x = s := fun s => Iff.rfl
    simp only [mem_union, mem_inter_iff, h6]
    cases hs : G.side x
    · simp only [ite_true, true_and, Bool.false_eq_true, false_and, or_false]; exact h3
    · simp only [Bool.true_eq_false, ite_false, false_and, true_and, false_or]; exact h5
  choose O hO hOE using h1
  have h2 : ∀ A : Fin k → Bool, ∃ W, IsOpen W ∧ E ∩ (fun x => fun r => if A r then f x r else g x r) ⁻¹' {v} = E ∩ W := fun A =>
    (hf.comb (fun a b r => if A r then a r else b r) hg).fiber_eq v
  choose W hW hWE using h2
  have h3 : E ∩ combine G f g ⁻¹' {v} = ⋃ A : Fin k → Bool, (E ∩ W A) ∩ ⋂ r, if A r then O r else (O r)ᶜ := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨fun r => decide (x ∈ O r), ?_, mem_iInter.2 fun r => ?_⟩
      · rw [← hWE]
        refine ⟨hx, ?_⟩
        rw [mem_preimage, mem_singleton_iff] at h ⊢
        rw [← h]
        funext r
        rw [combine]
        simp only [decide_eq_true_eq]
        exact if_congr (hOE r x hx).symm rfl rfl
      · by_cases h4 : x ∈ O r
        · rw [ite_eq_left (decide_eq_true h4)]; exact h4
        · rw [ite_eq_right fun h5 => h4 (of_decide_eq_true h5)]; exact h4
    · rintro ⟨A, h4, h5⟩
      rw [← hWE] at h4
      refine ⟨h4.1, ?_⟩
      have h6 := h4.2
      rw [mem_preimage, mem_singleton_iff] at h6 ⊢
      rw [← h6]
      funext r
      rw [combine]
      refine if_congr ((hOE r x h4.1).trans ?_) rfl rfl
      have h7 := mem_iInter.1 h5 r
      cases hA : A r
      · rw [hA, ite_eq_right Bool.false_ne_true] at h7
        exact ⟨fun h => absurd h h7, fun h => absurd h Bool.false_ne_true⟩
      · rw [hA, ite_eq_left rfl] at h7
        exact ⟨fun _ => rfl, fun _ => h7⟩
  rw [h3]
  refine IsFSigma.iUnion fun A => (hE.inter (IsFSigma.of_isOpen hb (hW A))).inter (isFSigma_iInter fun r => ?_)
  split_ifs
  · exact IsFSigma.of_isOpen hb (hO r)
  · exact IsFSigma.of_isClosed (hO r).isClosed_compl

/-- **The combination is of Baire class one.** -/
theorem baireOne_combine [CompactSpace V] [Finite I] [Countable J] (hb : TopologicalSpace.IsTopologicalBasis {U : Set V | IsClopen U}) (P : Pieces V J)
    (hf : ∀ j, RelLC (P.set j) f) (hg : ∀ j, RelLC (P.set j) g) (sf : ∀ j, Stays G (P.set j) f) (sg : ∀ j, Stays G (P.set j) g) :
    BaireOne (combine G f g) := by
  classical
  have := Fintype.ofFinite I
  refine baireOne_of_fSigma_fibers hb fun v => ?_
  have h1 : combine G f g ⁻¹' {v} = ⋃ j, P.set j ∩ combine G f g ⁻¹' {v} := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => (P.cover x).imp fun j hj => ⟨hj, hx⟩, fun ⟨j, hj⟩ => hj.2⟩
  rw [h1]
  exact IsFSigma.iUnion fun j => fsigma_combine hb (P.fsigma j) (hf j) (hg j) (sf j) (sg j) v

end Fibers

/-! ### The named edges -/

section Names

variable {I X C J : Type} [TopologicalSpace X] [Fintype I]

/-- A load that covers side `s` with `k` copies and whose sums are at most `k` everywhere. -/
structure Exact (M : Sys I X) (side : X → Bool) (s : Bool) (k : ℕ) (f : I → X → ℕ) : Prop extends IsLoad M f where
  source : ∀ x, side x = s → ∑ i, f i x = k
  le : ∀ x, ∑ i, f i x ≤ k

variable {M : Sys I X} {side : X → Bool} {s : Bool} {k k' : ℕ} {f f' : I → X → ℕ}

theorem Exact.covers (h : Exact M side s k f) : Covers M side s k f := ⟨h.toIsLoad, fun x hx => (h.source x hx).ge, fun x _ => h.le x⟩

theorem Exact.zero (side : X → Bool) (s : Bool) : Exact M side s 0 0 :=
  ⟨IsLoad.zero, fun _ _ => Finset.sum_eq_zero fun _ _ => rfl, fun _ => (Finset.sum_eq_zero fun _ _ => rfl).le⟩

theorem Exact.add (h : Exact M side s k f) (h' : Exact M side s k' f') : Exact M side s (k + k') (f + f') := by
  have h1 : ∀ x, ∑ i, (f + f') i x = ∑ i, f i x + ∑ i, f' i x := fun x => by rw [← Finset.sum_add_distrib]; rfl
  exact ⟨h.toIsLoad.add h'.toIsLoad, fun x hx => by rw [h1, h.source x hx, h'.source x hx], fun x => by rw [h1]; exact add_le_add (h.le x) (h'.le x)⟩

theorem Perfect.exact (h : Perfect M k f) (side : X → Bool) (s : Bool) : Exact M side s k f := ⟨h.toIsLoad, fun x _ => h.total x, fun x => (h.total x).le⟩

theorem isReg_relLC (E : Set X) : IsReg (X := X) fun f => RelLC E f := ⟨fun F _ _ ha hb => (RelLC.of_lc ha).comb F hb, fun h => RelLC.pi h⟩

/-- The load is locally constant on every piece, and the edges with positive load stay in the pieces. -/
structure Piecewise (M : Sys I X) (P : Pieces X J) (f : I → X → ℕ) : Prop where
  lc : ∀ j i, RelLC (P.set j) (f i)
  stay : ∀ j i, ∀ x ∈ M.act i, f i x ≠ 0 → x ∈ P.set j → M.t i x ∈ P.set j

omit [Fintype I] in
theorem Piecewise.zero (P : Pieces X J) : Piecewise M P 0 := ⟨fun _ _ => RelLC.const 0, fun _ _ _ _ h => absurd rfl h⟩

omit [Fintype I] in
theorem Piecewise.add {P : Pieces X J} (h : Piecewise M P f) (h' : Piecewise M P f') : Piecewise M P (f + f') where
  lc j i := (h.lc j i).comb (fun a b => a + b) (h'.lc j i)
  stay j i x hx h1 hj := by
    by_cases h2 : f i x = 0
    · refine h'.stay j i x hx (fun h3 => h1 ?_) hj
      change f i x + f' i x = 0
      rw [h2, h3]
    · exact h.stay j i x hx h2 hj

namespace Paint

variable [Fintype C] (Q : Paint M C) (hM : M.Top) (hF : M.Forest)

/-- **One-sided matchings of Baire class one.** -/
theorem baireSide_of_pieces [CompactSpace X] [SecondCountableTopology X] [Countable J] (hb : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    {P : Pieces X J} (hf : Exact M Q.side s k f) (hP : Piecewise M P f) : k ∈ (Q.graph hM hF).baireSide s :=
  (Q.mem_baireSide hM hF).2 ⟨f, hf.covers, fun i => P.baireOne hb (fun x => (Finset.single_le_sum (f := fun i => f i x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (hf.le x)) fun j => hP.lc j i⟩

/-- **Perfect matchings of Baire class one** from loads for the two sides. -/
theorem bairePerfect_of_pieces [CompactSpace X] [SecondCountableTopology X] [Countable J] (hb : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U})
    {P : Pieces X J} {f : Bool → I → X → ℕ} (hf : ∀ s, Exact M Q.side s k (f s)) (hP : ∀ s, Piecewise M P (f s)) : k ∈ (Q.graph hM hF).bairePerfect := by
  let G := Q.graph hM hF
  let ℓ : Bool → X → C → ℕ := fun s => Q.toColors (f s)
  have hv : ∀ s, G.ValidLoad (ℓ s) := fun s => Q.valid_toColors hM hF (hf s).toIsLoad
  have hsum : ∀ s x, ∑ c, ℓ s x c = ∑ i, f s i x := fun s x => Q.sum_toColors (hf s).toIsLoad x
  have hle : ∀ s x, ∑ c, ℓ s x c ≤ k := fun s x => by rw [hsum]; exact (hf s).le x
  have hlc : ∀ s j, RelLC (P.set j) (ℓ s) := fun s j => Q.reg_toColors hM (isReg_relLC (P.set j)) ((hP s).lc j)
  have hst : ∀ s j, ∀ x ∈ P.set j, ∀ c, ℓ s x c ≠ 0 → G.turn c x ∈ P.set j := fun s j x hx c hc => by
    classical
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have h1 : x ∈ Q.dom i c := by_contra fun h => hi (ite_eq_right h)
    rw [ite_eq_left h1] at hi
    obtain rfl : Q.col i x = c := h1.2
    rw [show G.turn (Q.col i x) x = M.t i x from Q.turn_eq hM hF h1.1]
    exact (hP s).stay j i x h1.1 hi hx
  have hcov : ∀ s, G.CoversSide s k (G.instOfLoad k (ℓ s)) := fun s =>
    ⟨G.instOfLoad_isMatching (hv s) (hle s), fun x r hx => G.instOfLoad_isSome_of_sum_eq (hv s) (hle s) (by rw [hsum]; exact (hf s).source x hx) r⟩
  exact ⟨combine G (G.instOfLoad k (ℓ false)) (G.instOfLoad k (ℓ true)), combine_isPerfect (hcov false) (hcov true),
    baireOne_combine hb P (fun j => relLC_instOfLoad (hlc false j) (hst false j) k) (fun j => relLC_instOfLoad (hlc true j) (hst true j) k)
      (fun j => stays_instOfLoad (hst false j) k) fun j => stays_instOfLoad (hst true j) k⟩

end Paint

end Names

end Paper11
