import Paper2.Completion
import Paper2.Coverage

/-! Section 9.1. Invariant mass detects every unused clopen set of copies. -/

noncomputable section
open Classical
namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] [CompactSpace V] {ν : Set V → ℝ}

/-- A missing copy on a nonempty clopen contributes strictly positive mass.
We use only finite additivity. -/
theorem stack_eq_of_full_support (hv : IsClopenProb ν)
    (full : ∀ U, IsClopen U → U.Nonempty → 0 < ν U)
    {p q : V → ℕ} (hp : IsLocallyConstant p) (hq : IsLocallyConstant q)
    (hle : p ≤ q) (he : stackValue ν p = stackValue ν q) : p = q := by
  have hν := prob_value hv
  let D : Set V := {x | p x < q x}
  have hd : IsClopen D := by
    have hl := hp.prodMk hq
    exact ⟨isOpen_compl_iff.mp (hl {u | ¬ u.1 < u.2}),hl {u | u.1 < u.2}⟩
  let r := p + stack D 1
  have hr : IsLocallyConstant r := hp.add (stack_lc hd 1)
  have hrq : r ≤ q := by
    intro x
    have := hle x
    simp only [r,Pi.add_apply,stack,D,Set.mem_ofPred_eq]
    split <;> omega
  let E := q - r
  have hE : IsLocallyConstant E := hq.comp₂ hr (· - ·)
  have hpos : 0 ≤ stackValue ν E :=
    finsum_nonneg fun n => nsmul_nonneg (hv.nonneg _ (hE.isClopen_fiber n)) _
  have hdec : q = p + stack D 1 + E := by
    funext x
    exact (Nat.add_sub_of_le (hrq x)).symm
  rw [hdec,hν.add_value hr hE] at he
  change stackValue ν p = stackValue ν (p + stack D 1) + stackValue ν E at he
  rw [hν.add_value hp (stack_lc hd 1),hν.stack hd,one_smul] at he
  funext x
  apply (hle x).eq_or_lt.resolve_right
  intro hx
  have := full D hd ⟨x,hx⟩
  linarith

variable [Fintype I] {G : Graph V I} {A : Set V} {d k : ℕ}

/-- The unit load counts each vertex exactly d times. -/
theorem Regular.equal_mass (hd : G.Regular d) (hd' : 0 < d)
    (hv : IsClopenProb ν) (hs : ∀ r ∈ G.pairs, ν r.1 = ν r.2) :
    ν G.left = ν G.leftᶜ := by
  have hν := prob_value hv
  have hr : G.Route (stack G.left d) (stack G.leftᶜ d) :=
    G.clopen_le_word (G.degree_mem hd)
  have he := hr.preserves hν hs
  rw [hν.stack G.left_clopen,hν.stack G.left_clopen.compl,nsmul_eq_mul,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) he

variable {u : V → PartialInstructions I k}

/-- Count the matched copies on each side. The covered side already
has full mass. The target stack is bounded by the opposite full stack. -/
theorem Covers.counts_perfect (h : G.Covers A u) (hl : IsLocallyConstant u)
    (hA : A = G.left ∨ A = G.leftᶜ) (hd : G.Regular d) (hd' : 0 < d)
    (hv : IsClopenProb ν) (hs : ∀ r ∈ G.pairs, ν r.1 = ν r.2)
    (full : ∀ U, IsClopen U → U.Nonempty → 0 < ν U) :
    G.Perfect (partialCounts ∘ u) k := by
  have hν := prob_value hv
  let w := partialCounts ∘ u
  let p := fun x => if x ∈ G.left then ∑ i, w x i else 0
  let q := fun x => if x ∈ G.left then 0 else ∑ i, w x i
  have hr : G.Route p q := Route.edge h.counts_valid (hl.comp _)
  have he := hr.preserves hν hs
  have hm : stackValue ν (stack G.left k) = stackValue ν (stack G.leftᶜ k) := by
    rw [hν.stack G.left_clopen,hν.stack G.left_clopen.compl,hd.equal_mass hd' hv hs]
  have upper (x : V) : ∑ i, w x i ≤ k := by
    have ht := total_partialCounts (u x)
    exact (Nat.le_add_left _ _).trans_eq ht
  have hp : p ≤ stack G.left k := by
    intro x
    by_cases hx : x ∈ G.left <;> simp [stack,p,hx,upper]
  have hq : q ≤ stack G.leftᶜ k := by
    intro x
    by_cases hx : x ∈ G.left <;> simp [stack,q,hx,upper]
  have both : p = stack G.left k ∧ q = stack G.leftᶜ k := by
    have lower : ∀ x ∈ A, k ≤ ∑ i, w x i := h.capacity.source
    rcases hA with rfl | rfl
    · have ep : p = stack G.left k := by
        funext x
        by_cases hx : x ∈ G.left
        · simp [p,stack,hx,le_antisymm (upper x) (lower x hx)]
        · simp [p,stack,hx]
      rw [ep] at he
      exact ⟨ep,stack_eq_of_full_support hv full hr.lc.2 (stack_lc G.left_clopen.compl k)
        hq (he.symm.trans hm)⟩
    · have eq : q = stack G.leftᶜ k := by
        funext x
        by_cases hx : x ∈ G.left
        · simp [q,stack,hx]
        · simp [q,stack,hx,le_antisymm (upper x) (lower x hx)]
      rw [eq] at he
      exact ⟨stack_eq_of_full_support hv full hr.lc.1 (stack_lc G.left_clopen k)
        hp (he.trans hm.symm),eq⟩
  refine ⟨h.counts_valid,fun x => ?_⟩
  by_cases hx : x ∈ G.left
  · simpa [p,stack,hx,w] using congrFun both.1 x
  · simpa [q,stack,hx,w] using congrFun both.2 x

/-- The very same instructions are total. This is stronger than just
asserting existence of some perfect matching at k. -/
theorem Covers.no_unused (h : G.Covers A u) (hl : IsLocallyConstant u)
    (hA : A = G.left ∨ A = G.leftᶜ) (hd : G.Regular d) (hd' : 0 < d)
    (hv : IsClopenProb ν) (hs : ∀ r ∈ G.pairs, ν r.1 = ν r.2)
    (full : ∀ U, IsClopen U → U.Nonempty → 0 < ν U) :
    ∀ x a, u x a ≠ none := by
  intro x a ha
  have he := total_partialCounts (u x)
  have ht : (∑ i, partialCounts (u x) i) = k :=
    (h.counts_perfect hl hA hd hd' hv hs full).total x
  have hpos : 0 < Fintype.card (Copies (u x) none) :=
    Fintype.card_pos_iff.mpr ⟨⟨a,by rw [ha]; rfl⟩⟩
  omega

theorem Minimal.clopen_coverage_iff (hm : G.Minimal) (hd : G.Regular d) (hd' : 0 < d)
    (hinv : HasInvariantProb G.pairs) (hA : A = G.left ∨ A = G.leftᶜ) :
    (∃ u : V → PartialInstructions I k, G.Covers A u ∧ IsLocallyConstant u) ↔
      k ∈ G.clopenSpectrum := by
  obtain ⟨ν,hv,hs⟩ := hinv
  constructor
  · rintro ⟨u,h,hl⟩
    exact ⟨_,h.counts_perfect hl hA hd hd' hv hs (fun _ => hm.full_support hv hs),hl.comp _⟩
  · rintro ⟨w,hw,hl⟩
    have ha : G.IsSide A := by
      rcases hA with rfl | rfl
      · exact G.left_isSide
      · exact G.right_isSide
    exact (offers_iff_covers ha k).mp
      ⟨w,hw.toValid,hl,fun x _ => (hw.total x).ge,fun x _ => (hw.total x).le⟩

end Paper2.Graph
