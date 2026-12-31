import Paper4.FourExact

/-!
# Paper 4: the first limit of a conflict (Sections 9.2 to 9.6)

We state what has to be excluded near the sphere: long walks of forced choices, walks between two marks, and targets with three
sources that all come from marks. If one of these occurs for data arbitrarily close to the reference data with the angles `α` and
`γ`, then it occurs in the limit for walks on the sphere. This is the statement `Config`.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Statement

variable {a : ℕ} (D : FourData a) (S : Set 𝔽)

/-- A walk of forced choices leads from a mark to `x`. -/
def FourData.Reserved (x : 𝔽) : Prop := ∃ l y k, D.Walk S l y k ∧ D.Marked S (y 0) ∧ y l = x

/-- **The three exclusions of Lemma 12.** -/
structure FourData.Separated : Prop where
  walk : ∀ x k, ¬D.Walk S 147 x k
  ends : ∀ l x k, D.Walk S l x k → D.Marked S (x 0) → D.Marked S (x l) → l = 0
  rowA : ∀ j y, ¬(D.Reserved S y ∧ D.Reserved S ((D.move (.inl j, false)).symm y) ∧ D.Reserved S ((D.move (.inl j, true)).symm y))
  rowB : ∀ y, ¬(D.Reserved S y ∧ D.Reserved S ((D.move lR).symm y) ∧ D.Reserved S ((D.move lS).symm y))
  rowC : ∀ y, (D.move (lC true)).symm y ∈ S → (D.move (lC false)).symm y ∈ S →
    ¬(D.Reserved S y ∧ D.Reserved S ((D.move (lC true)).symm y))

end Statement

section Exact

/-- A walk on the sphere that starts at a mark. -/
structure ExactStart (γ r : ℝ) (l : ℕ) (k : ℕ → Kind) (X : ℕ → 𝔽) (sh : ℕ → Prop) : Prop extends ExactWalk γ r l k X sh where
  start : AtMark (X 0)
  norm_start : ‖X 0‖ ^ 2 = r ^ 2
  no_fwd : 0 < l → ∀ c, k 0 ≠ .fwd c
  enter : 0 < l → ∀ c, k 0 = .bwd c → ⟪X 1, refE4⟫ = 0 ∧ 2 * ⟪X 1, refD4⟫ + ⟪X 0, refD4⟫ ≤ 0

/-- A walk from a mark on the sphere ends at `Y`. -/
def EndsAt (γ r : ℝ) (Y : 𝔽) : Prop := ∃ l k X sh, l < 147 ∧ ExactStart γ r l k X sh ∧ X l = Y

/-- A conflict on the sphere for the angles `α` and `γ`. -/
def Config (α γ r : ℝ) : Prop :=
  (∃ k X sh, ExactWalk γ r 147 k X sh) ∨
  (∃ l k X sh, l < 147 ∧ 0 < l ∧ ExactStart γ r l k X sh ∧ AtMark (X l) ∧ ∀ c, k (l - 1) ≠ .bwd c) ∨
  (∃ Y, EndsAt γ r Y ∧ EndsAt γ r (turn4 (-α) Y) ∧ EndsAt γ r (turn4 (-(3 * α)) Y)) ∨
  (∃ Y, EndsAt γ r Y ∧ EndsAt γ r (refR.symm Y) ∧ EndsAt γ r (turn4 (-α) Y)) ∨
  ∃ l k X sh l' k' X' sh', l < 147 ∧ l' < 147 ∧ ExactStart γ r l k X sh ∧ ExactStart γ r l' k' X' sh' ∧
    X' l' = turn4 (-(2 * γ)) (X l) ∧ 0 < l ∧ (∀ c, k (l - 1) ≠ .bwd c) ∧ (0 < l' → k' (l' - 1) ≠ .fwd true)

end Exact

section Extract

instance : Finite Kind := by
  let f : Bool ⊕ Bool × Bool → Kind := fun t => match t with
    | .inl true => .up
    | .inl false => .down
    | .inr (true, c) => .fwd c
    | .inr (false, c) => .bwd c
  refine Finite.of_surjective f fun k => ?_
  cases k with
  | up => exact ⟨.inl true, rfl⟩
  | down => exact ⟨.inl false, rfl⟩
  | fwd c => exact ⟨.inr (true, c), rfl⟩
  | bwd c => exact ⟨.inr (false, c), rfl⟩

theorem exists_limit4 {Ω : Type*} {r : ℝ} (𝓥 : Ultrafilter Ω) {y : Ω → 𝔽} (h : ∀ᶠ ω in (𝓥 : Filter Ω), ‖y ω‖ ≤ r) :
    ∃ Y, Tendsto y 𝓥 (𝓝 Y) := by
  obtain ⟨Y, -, hY⟩ := (isCompact_closedBall (0 : 𝔽) r).ultrafilter_le_nhds (𝓥.map y) (by
    rw [le_principal_iff]
    exact h.mono fun ω hω => mem_closedBall_zero_iff.2 hω)
  exact ⟨Y, hY⟩

/-- Along an ultrafilter the kinds of bounded walks are constant, and their points converge. -/
theorem extract_walk {Ω : Type*} (𝓥 : Ultrafilter Ω) {L : ℕ} {r : ℝ} {l : Ω → ℕ} {k : Ω → ℕ → Kind} {x : Ω → ℕ → 𝔽}
    (hl : ∀ᶠ ω in (𝓥 : Filter Ω), l ω < L) (hb : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ i ≤ l ω, ‖x ω i‖ ≤ r) :
    ∃ (l₀ : ℕ) (k₀ : ℕ → Kind) (X : ℕ → 𝔽), l₀ < L ∧ (∀ᶠ ω in (𝓥 : Filter Ω), l ω = l₀ ∧ ∀ i < l₀, k ω i = k₀ i) ∧
      ∀ i ≤ l₀, Tendsto (fun ω => x ω i) 𝓥 (𝓝 (X i)) := by
  obtain ⟨m, hm⟩ := 𝓥.exists_const fun ω => (⟨min (l ω) L, by omega⟩ : Fin (L + 1))
  choose k₀ hk₀ using fun i => 𝓥.exists_const fun ω => k ω i
  have hl₀ : ∀ᶠ ω in (𝓥 : Filter Ω), l ω = m.val := by
    filter_upwards [hm, hl] with ω h1 h2
    have h3 : min (l ω) L = m.val := congrArg Fin.val h1
    omega
  have hmL : m.val < L := by
    obtain ⟨ω, h1, h2⟩ := (hl₀.and hl).exists
    omega
  have hlim : ∀ i, ∃ Y, i ≤ m.val → Tendsto (fun ω => x ω i) 𝓥 (𝓝 Y) := by
    intro i
    by_cases hi : i ≤ m.val
    · obtain ⟨Y, hY⟩ := exists_limit4 (r := r) 𝓥 (y := fun ω => x ω i) (by
        filter_upwards [hb, hl₀] with ω h1 h2
        exact h1 i (h2.symm ▸ hi))
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose X hX using hlim
  refine ⟨m.val, k₀, X, hmL, ?_, hX⟩
  have h1 : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ i ∈ Finset.range m.val, k ω i = k₀ i := (Filter.eventually_all_finset _).2 fun i _ => hk₀ i
  filter_upwards [hl₀, h1] with ω h2 h3
  exact ⟨h2, fun i hi => h3 i (Finset.mem_range.2 hi)⟩

theorem FourData.Walk.congr {a : ℕ} {D : FourData a} {S : Set 𝔽} {l : ℕ} {x : ℕ → 𝔽} {k k' : ℕ → Kind} (h : D.Walk S l x k)
    (hk : ∀ i < l, k i = k' i) : D.Walk S l x k' where
  mem := h.mem
  step i hi := hk i hi ▸ h.step i hi
  next i hi := by
    rw [← hk i (by omega), ← hk (i + 1) hi]
    exact h.next i hi

end Extract

variable {a : ℕ} {Ω : Type*} {D : Ω → FourData a} {α γ r : ℝ} {S : Set 𝔽}

section Start

variable {𝓤 : Filter Ω} [𝓤.NeBot] (h : FourApproach 𝓤 D α γ) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)
include h hS hS' hr

/-- **The first limit of a walk from a mark.** -/
theorem FourSettles.exactStart {l : ℕ} {x : Ω → ℕ → 𝔽} {k : ℕ → Kind} {X : ℕ → 𝔽} (hW : ∀ᶠ ω in 𝓤, (D ω).Walk S l (x ω) k)
    (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S (x ω 0)) (hX : ∀ i ≤ l, Tendsto (fun ω => x ω i) 𝓤 (𝓝 (X i))) :
    ExactStart γ r l k X fun i => Tendsto (fun ω => depth r (D ω).t (x ω i) / (D ω).δ) 𝓤 (𝓝 0) := by
  obtain ⟨h1, h2⟩ := h.mark_at hS hS' hr hM (hX 0 (Nat.zero_le _))
  refine { h.exactWalk hS hS' hr hW hX with start := h1, norm_start := h2, no_fwd := fun hl c hc => ?_, enter := fun hl c hc => ?_ }
  · obtain ⟨ω, h3, h4⟩ := (hW.and hM).exists
    have h5 := h3.step 0 hl
    rw [hc] at h5
    exact h4.2 c _ h5.eq h5.snd
  · refine h.enter hS hS' hr (c := c) ?_ hM (hX 1 hl) (hX 0 (Nat.zero_le _))
    exact hW.mono fun ω hω => by
      have h5 := hω.step 0 hl
      rw [hc] at h5
      exact h5

end Start

variable {𝓕 : Filter Ω} (h : FourApproach 𝓕 D α γ) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)
include h hS hS' hr

/-- **The first limit.** If there is no conflict on the sphere for the angles `α` and `γ`, then the data have none eventually. -/
theorem FourSettles.separated (hcon : ¬Config α γ r) : ∀ᶠ ω in 𝓕, (D ω).Separated S := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝓥 h𝓥 => ?_
  by_contra hbad
  have hU : FourApproach 𝓥 D α γ := h.mono h𝓥
  have hbad' : ∀ᶠ ω in (𝓥 : Filter Ω), ¬(D ω).Separated S := Ultrafilter.compl_mem_iff_notMem.2 hbad
  -- a bounded walk from a mark has a limit
  have hstart : ∀ {y : Ω → 𝔽} {Y : 𝔽}, Tendsto y 𝓥 (𝓝 Y) →
      (∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : ℕ × (ℕ → 𝔽) × (ℕ → Kind), p.1 < 147 ∧ (D ω).Walk S p.1 p.2.1 p.2.2 ∧
        (D ω).Marked S (p.2.1 0) ∧ p.2.1 p.1 = y ω) → EndsAt γ r Y := by
    intro y Y hy hex
    obtain ⟨p, hp⟩ := hex.choice
    obtain ⟨l, k, X, hl, h1, h2⟩ := extract_walk 𝓥 (L := 147) (r := r) (l := fun ω => (p ω).1) (k := fun ω => (p ω).2.2)
      (x := fun ω => (p ω).2.1) (hp.mono fun ω hω => hω.1) (hp.mono fun ω hω i hi => hS _ (hω.2.1.mem i hi))
    have h3 : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Walk S l (p ω).2.1 k := by
      filter_upwards [hp, h1] with ω h4 h5
      have h6 := h4.2.1
      rw [h5.1] at h6
      exact h6.congr h5.2
    refine ⟨l, k, X, _, hl, hU.exactStart hS hS' hr h3 (hp.mono fun ω hω => hω.2.2.1) h2, ?_⟩
    refine tendsto_nhds_unique (h2 l le_rfl) (hy.congr' ?_)
    filter_upwards [hp, h1] with ω h4 h5
    rw [← h4.2.2.2, h5.1]
  by_cases hlong : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ x k, (D ω).Walk S 147 x k
  · -- a long walk
    have hlong' : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : (ℕ → 𝔽) × (ℕ → Kind), (D ω).Walk S 147 p.1 p.2 :=
      hlong.mono fun ω ⟨x, k, hω⟩ => ⟨(x, k), hω⟩
    obtain ⟨p, hp⟩ := hlong'.choice
    obtain ⟨l, k, X, hl, h1, h2⟩ := extract_walk 𝓥 (L := 148) (r := r) (l := fun _ => 147) (k := fun ω => (p ω).2)
      (x := fun ω => (p ω).1) (Eventually.of_forall fun _ => by norm_num) (hp.mono fun ω hω i hi => hS _ (hω.mem i hi))
    obtain ⟨-, hl', -⟩ := h1.exists
    subst hl'
    refine hcon (Or.inl ⟨k, X, _, hU.exactWalk hS hS' hr ?_ h2⟩)
    filter_upwards [hp, h1] with ω h4 h5
    exact h4.congr h5.2
  have hshort : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ l x k, (D ω).Walk S l x k → l < 147 := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hlong] with ω hω l x k h1
    by_contra h2
    exact hω ⟨x, k, h1.mono (not_lt.1 h2)⟩
  have hres : ∀ {y : Ω → 𝔽} {Y : 𝔽}, Tendsto y 𝓥 (𝓝 Y) → (∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Reserved S (y ω)) → EndsAt γ r Y := by
    intro y Y hy hex
    refine hstart hy ?_
    filter_upwards [hex, hshort] with ω ⟨l, z, k, h1, h2, h3⟩ h4
    exact ⟨(l, z, k), h4 l z k h1, h1, h2, h3⟩
  have hmem : ∀ {ω : Ω} {y : 𝔽}, (D ω).Reserved S y → y ∈ S := fun {ω y} ⟨l, z, k, h1, _, h3⟩ => h3 ▸ h1.mem l le_rfl
  have hlim : ∀ {y : Ω → 𝔽}, (∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Reserved S (y ω)) → ∃ Y, Tendsto y 𝓥 (𝓝 Y) := fun h1 =>
    exists_limit4 (r := r) 𝓥 (h1.mono fun ω hω => hS _ (hmem hω))
  have hsymm : ∀ (s : FourLetter a) {y : Ω → 𝔽} {Y : 𝔽}, Tendsto y 𝓥 (𝓝 Y) →
      Tendsto (fun ω => ((D ω).move s).symm (y ω)) 𝓥 (𝓝 ((refL α γ s).symm Y)) := fun s y Y hy => (hU.letter s).inv hy
  have hturn : ∀ (b : ℝ) (Y : 𝔽), (turn4 b).symm Y = turn4 (-b) Y := fun b Y => by
    rw [LinearIsometryEquiv.symm_apply_eq, ← turn4_add, add_neg_cancel, turn4_zero]
  -- the kinds of conflicts
  have hcases : ∀ᶠ ω in (𝓥 : Filter Ω),
      (∃ l x k, (D ω).Walk S l x k ∧ (D ω).Marked S (x 0) ∧ (D ω).Marked S (x l) ∧ l ≠ 0) ∨
      (∃ j y, (D ω).Reserved S y ∧ (D ω).Reserved S (((D ω).move (.inl j, false)).symm y) ∧
        (D ω).Reserved S (((D ω).move (.inl j, true)).symm y)) ∨
      (∃ y, (D ω).Reserved S y ∧ (D ω).Reserved S (((D ω).move lR).symm y) ∧ (D ω).Reserved S (((D ω).move lS).symm y)) ∨
      ∃ y, ((D ω).move (lC true)).symm y ∈ S ∧ ((D ω).move (lC false)).symm y ∈ S ∧ (D ω).Reserved S y ∧
        (D ω).Reserved S (((D ω).move (lC true)).symm y) := by
    filter_upwards [hbad', Ultrafilter.compl_mem_iff_notMem.2 hlong] with ω h1 h2
    by_contra h3
    push Not at h3
    obtain ⟨h4, h5, h6, h7⟩ := h3
    refine h1 ⟨fun x k h8 => h2 ⟨x, k, h8⟩, fun l x k h8 h9 h10 => h4 l x k h8 h9 h10, fun j y h8 => h5 j y h8.1 h8.2.1 h8.2.2,
      fun y h8 => h6 y h8.1 h8.2.1 h8.2.2, fun y h8 h9 h10 => h7 y h8 h9 h10.1 h10.2⟩
  rcases Ultrafilter.eventually_or.1 hcases with h1 | h1
  · -- a walk between two marks
    have h2 : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : ℕ × (ℕ → 𝔽) × (ℕ → Kind), (D ω).Walk S p.1 p.2.1 p.2.2 ∧ (D ω).Marked S (p.2.1 0) ∧
        (D ω).Marked S (p.2.1 p.1) ∧ p.1 ≠ 0 := h1.mono fun ω ⟨l, x, k, hω⟩ => ⟨(l, x, k), hω⟩
    obtain ⟨p, hp⟩ := h2.choice
    obtain ⟨l, k, X, hl, h3, h4⟩ := extract_walk 𝓥 (L := 147) (r := r) (l := fun ω => (p ω).1) (k := fun ω => (p ω).2.2)
      (x := fun ω => (p ω).2.1) (by filter_upwards [hp, hshort] with ω h5 h6; exact h6 _ _ _ h5.1)
      (hp.mono fun ω hω i hi => hS _ (hω.1.mem i hi))
    have h5 : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Walk S l (p ω).2.1 k := by
      filter_upwards [hp, h3] with ω h6 h7
      have h8 := h6.1
      rw [h7.1] at h8
      exact h8.congr h7.2
    have h6 : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Marked S ((p ω).2.1 l) := by
      filter_upwards [hp, h3] with ω h7 h8
      rw [← h8.1]
      exact h7.2.2.1
    have hl0 : 0 < l := by
      obtain ⟨ω, h7, h8⟩ := (hp.and h3).exists
      have := h7.2.2.2
      omega
    refine hcon (Or.inr (Or.inl ⟨l, k, X, _, hl, hl0, hU.exactStart hS hS' hr h5 (hp.mono fun ω hω => hω.2.1) h4,
      (hU.mark_at hS hS' hr h6 (h4 l le_rfl)).1, fun c hc => ?_⟩))
    obtain ⟨ω, h7, h8⟩ := (h5.and h6).exists
    have h9 := h7.step (l - 1) (by omega)
    rw [hc, Nat.sub_add_cancel hl0] at h9
    exact h8.2 c _ h9.eq h9.snd
  rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
  · -- row A
    have h2 : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : Fin a × 𝔽, (D ω).Reserved S p.2 ∧
        (D ω).Reserved S (((D ω).move (.inl p.1, false)).symm p.2) ∧ (D ω).Reserved S (((D ω).move (.inl p.1, true)).symm p.2) :=
      h1.mono fun ω ⟨j, y, hω⟩ => ⟨(j, y), hω⟩
    obtain ⟨p, hp⟩ := h2.choice
    obtain ⟨j, hj⟩ := 𝓥.exists_const fun ω => (p ω).1
    obtain ⟨Y, hY⟩ := hlim (y := fun ω => (p ω).2) (hp.mono fun ω hω => hω.1)
    refine hcon (Or.inr (Or.inr (Or.inl ⟨Y, hres hY (hp.mono fun ω hω => hω.1), ?_, ?_⟩)))
    · have h3 := hres (hsymm (.inl j, false) hY) (by filter_upwards [hp, hj] with ω h4 h5; exact h5 ▸ h4.2.1)
      rwa [show (refL α γ (.inl j, false) : 𝔽 ≃ₗᵢ[ℝ] 𝔽) = turn4 (1 * α) from rfl, hturn, one_mul] at h3
    · have h3 := hres (hsymm (.inl j, true) hY) (by filter_upwards [hp, hj] with ω h4 h5; exact h5 ▸ h4.2.2)
      rwa [show (refL α γ (.inl j, true) : 𝔽 ≃ₗᵢ[ℝ] 𝔽) = turn4 (3 * α) from rfl, hturn] at h3
  rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
  · -- row B
    obtain ⟨y, hy⟩ := h1.choice
    obtain ⟨Y, hY⟩ := hlim (hy.mono fun ω hω => hω.1)
    refine hcon (Or.inr (Or.inr (Or.inr (Or.inl ⟨Y, hres hY (hy.mono fun ω hω => hω.1), ?_, ?_⟩))))
    · exact hres (hsymm lR hY) (hy.mono fun ω hω => hω.2.1)
    · have h3 := hres (hsymm lS hY) (hy.mono fun ω hω => hω.2.2)
      rwa [show (refL α γ (lS : FourLetter a) : 𝔽 ≃ₗᵢ[ℝ] 𝔽) = turn4 α from rfl, hturn] at h3
  · -- row C
    have h2 : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : ((ℕ × (ℕ → 𝔽) × (ℕ → Kind)) × (ℕ × (ℕ → 𝔽) × (ℕ → Kind))),
        ((D ω).Walk S p.1.1 p.1.2.1 p.1.2.2 ∧ (D ω).Marked S (p.1.2.1 0)) ∧
        ((D ω).Walk S p.2.1 p.2.2.1 p.2.2.2 ∧ (D ω).Marked S (p.2.2.1 0)) ∧
        p.2.2.1 p.2.1 = ((D ω).move (lC true)).symm (p.1.2.1 p.1.1) ∧ ((D ω).move (lC true)).symm (p.1.2.1 p.1.1) ∈ S ∧
        ((D ω).move (lC false)).symm (p.1.2.1 p.1.1) ∈ S := by
      refine h1.mono fun ω ⟨y, h3, h4, ⟨l, x, k, h5, h6, h7⟩, ⟨l', x', k', h8, h9, h10⟩⟩ => ?_
      subst h7
      exact ⟨((l, x, k), (l', x', k')), ⟨h5, h6⟩, ⟨h8, h9⟩, h10, h3, h4⟩
    obtain ⟨p, hp⟩ := h2.choice
    obtain ⟨l, k, X, hl, h3, h4⟩ := extract_walk 𝓥 (L := 147) (r := r) (l := fun ω => (p ω).1.1) (k := fun ω => (p ω).1.2.2)
      (x := fun ω => (p ω).1.2.1) (by filter_upwards [hp, hshort] with ω h5 h6; exact h6 _ _ _ h5.1.1)
      (hp.mono fun ω hω i hi => hS _ (hω.1.1.mem i hi))
    obtain ⟨l', k', X', hl', h3', h4'⟩ := extract_walk 𝓥 (L := 147) (r := r) (l := fun ω => (p ω).2.1) (k := fun ω => (p ω).2.2.2)
      (x := fun ω => (p ω).2.2.1) (by filter_upwards [hp, hshort] with ω h5 h6; exact h6 _ _ _ h5.2.1.1)
      (hp.mono fun ω hω i hi => hS _ (hω.2.1.1.mem i hi))
    have h5 : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Walk S l (p ω).1.2.1 k := by
      filter_upwards [hp, h3] with ω h6 h7
      have h8 := h6.1.1
      rw [h7.1] at h8
      exact h8.congr h7.2
    have h5' : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Walk S l' (p ω).2.2.1 k' := by
      filter_upwards [hp, h3'] with ω h6 h7
      have h8 := h6.2.1.1
      rw [h7.1] at h8
      exact h8.congr h7.2
    have h6 : ∀ᶠ ω in (𝓥 : Filter Ω), (p ω).2.2.1 l' = ((D ω).move (lC true)).symm ((p ω).1.2.1 l) ∧
        ∀ c, ((D ω).move (lC c)).symm ((p ω).1.2.1 l) ∈ S := by
      filter_upwards [hp, h3, h3'] with ω h7 h8 h9
      have h10 := h7.2.2
      rw [h8.1, h9.1] at h10
      refine ⟨h10.1, fun c => ?_⟩
      cases c
      exacts [h10.2.2, h10.2.1]
    refine hcon (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, k, X, _, l', k', X', _, hl, hl',
      hU.exactStart hS hS' hr h5 (hp.mono fun ω hω => hω.1.2) h4, hU.exactStart hS hS' hr h5' (hp.mono fun ω hω => hω.2.1.2) h4',
      ?_, ?_, fun c hc => ?_, fun hl0 hc => ?_⟩))))
    · have h7 := hsymm (lC true) (h4 l le_rfl)
      rw [show (refL α γ (lC true : FourLetter a) : 𝔽 ≃ₗᵢ[ℝ] 𝔽) = turn4 (2 * γ) from rfl, hturn] at h7
      exact tendsto_nhds_unique (h4' l' le_rfl) (h7.congr' (h6.mono fun ω hω => hω.1.symm))
    · rw [Nat.pos_iff_ne_zero]
      rintro rfl
      obtain ⟨ω, h7, h8⟩ := (h6.and hp).exists
      exact h8.1.2.2 true _ (((D ω).move (lC true)).apply_symm_apply _) (h7.2 true)
    · obtain ⟨ω, h7, h8⟩ := (h5.and h6).exists
      have hl0 : 0 < l := by
        rw [Nat.pos_iff_ne_zero]
        rintro rfl
        obtain ⟨ω', h9, h10⟩ := (h6.and hp).exists
        exact h10.1.2.2 true _ (((D ω').move (lC true)).apply_symm_apply _) (h9.2 true)
      have h9 := h7.step (l - 1) (by omega)
      rw [hc, Nat.sub_add_cancel hl0] at h9
      exact h9.other _ (((D ω).move (lC !c)).apply_symm_apply _) (h8.2 !c)
    · obtain ⟨ω, h7, h8⟩ := (h5'.and h6).exists
      have h9 := h7.step (l' - 1) (by omega)
      rw [hc, Nat.sub_add_cancel hl0] at h9
      -- the last step leaves the source of the target itself
      have h10 : (p ω).2.2.1 (l' - 1) = (p ω).1.2.1 l := by
        rw [← h9.eq, h8.1, IsometryEquiv.apply_symm_apply]
      rw [h10] at h9
      exact h9.other _ (((D ω).move (lC !true)).apply_symm_apply _) (h8.2 !true)

end Paper4
