import Paper4.FirstLimit
import Paper4.SecondLimit

/-!
# Paper 4: Lemma 12

For all sufficiently small angles there is no conflict on the sphere (`eventually_not_config`), and therefore none for all data that are
close enough to the reference data (`eventually_separated`): walks of forced choices have fewer than `147` steps, no such walk joins two
different marks, and every target with three sources has one that no walk from a mark reaches.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Congr

variable {γ r : ℝ} {l : ℕ} {k k' : ℕ → Kind} {X : ℕ → 𝔽} {sh : ℕ → Prop}

theorem ExactWalk.congr (h : ExactWalk γ r l k X sh) (hk : ∀ i < l, k i = k' i) : ExactWalk γ r l k' X sh where
  norm := h.norm
  next i hi := by
    rw [← hk i (by omega), ← hk (i + 1) hi]
    exact h.next i hi
  up i hi h1 := h.up i hi ((hk i hi).trans h1)
  down i hi h1 := h.down i hi ((hk i hi).trans h1)
  fwd i hi c h1 := h.fwd i hi c ((hk i hi).trans h1)
  bwd i hi c h1 := h.bwd i hi c ((hk i hi).trans h1)
  run_fwd u n hn h1 := h.run_fwd u n hn fun j hj => by
    rw [hk _ (by omega)]
    exact h1 j hj
  run_bwd u n hn h1 := h.run_bwd u n hn fun j hj => by
    rw [hk _ (by omega)]
    exact h1 j hj

theorem ExactStart.congr (h : ExactStart γ r l k X sh) (hk : ∀ i < l, k i = k' i) : ExactStart γ r l k' X sh :=
  { h.toExactWalk.congr hk with
    start := h.start
    norm_start := h.norm_start
    no_fwd := fun hl c => by
      rw [← hk 0 hl]
      exact h.no_fwd hl c
    enter := fun hl c h1 => h.enter hl c ((hk 0 hl).trans h1) }

theorem ExactStart.norm_eq (h : ExactStart γ r l k X sh) (hr : 0 ≤ r) {i : ℕ} (hi : i ≤ l) : ‖X i‖ = r := by
  have h1 : ‖X i‖ ^ 2 = r ^ 2 := by
    rcases i with - | i
    · exact h.norm_start
    · exact (h.norm i hi).2
  exact (sq_eq_sq₀ (norm_nonneg _) hr).1 h1

end Congr

/-- The powers of `refR` commute with the rotations `turn4`. -/
theorem refR_zpow_turn4 (n : ℤ) (a : ℝ) (x : 𝔽) : (refR ^ n) (turn4 a x) = turn4 a ((refR ^ n) x) := by
  have h : Commute refR (turn4 a) := LinearIsometryEquiv.ext fun x => refR_turn4 a x
  exact congrArg (fun f : 𝔽 ≃ₗᵢ[ℝ] 𝔽 => f x) (h.zpow_left n).eq

section Second

variable {Ω : Type*} (𝓥 : Ultrafilter Ω) {γ : Ω → ℝ} (hγ : Tendsto γ 𝓥 (𝓝 0)) (hγ' : ∀ᶠ ω in (𝓥 : Filter Ω), 0 < γ ω)
  {r : ℝ} (hr : 0 < r)
include hγ hγ' hr

/-- The limit of a family of walks from marks on the sphere. -/
theorem extract_start {l : Ω → ℕ} {k : Ω → ℕ → Kind} {X : Ω → ℕ → 𝔽} {sh : Ω → ℕ → Prop}
    (hl : ∀ᶠ ω in (𝓥 : Filter Ω), l ω < 147) (h : ∀ᶠ ω in (𝓥 : Filter Ω), ExactStart (γ ω) r (l ω) (k ω) (X ω) (sh ω)) :
    ∃ (l₀ : ℕ) (k₀ : ℕ → Kind) (Z : ℕ → 𝔽), MacroStart l₀ k₀ Z ∧ Z l₀ ≠ 0 ∧
      (∀ᶠ ω in (𝓥 : Filter Ω), l ω = l₀ ∧ ∀ i < l₀, k ω i = k₀ i) ∧
      (∀ᶠ ω in (𝓥 : Filter Ω), ExactStart (γ ω) r l₀ k₀ (X ω) (sh ω)) ∧
      ∀ i ≤ l₀, Tendsto (fun ω => X ω i) 𝓥 (𝓝 (Z i)) := by
  obtain ⟨l₀, k₀, Z, -, h1, h2⟩ := extract_walk 𝓥 (L := 147) (r := r) hl (h.mono fun ω hω i hi => (hω.norm_eq hr.le hi).le)
  have h3 : ∀ᶠ ω in (𝓥 : Filter Ω), ExactStart (γ ω) r l₀ k₀ (X ω) (sh ω) := by
    filter_upwards [h, h1] with ω h4 h5
    rw [h5.1] at h4
    exact h4.congr h5.2
  have h0 : ∀ i ≤ l₀, Z i ≠ 0 := by
    intro i hi h4
    have h5 := tendsto_nhds_unique (h2 i hi).norm (tendsto_const_nhds.congr' (h3.mono fun ω hω => (hω.norm_eq hr.le hi).symm))
    rw [h4, norm_zero] at h5
    exact hr.ne h5
  refine ⟨l₀, k₀, Z, ?_, h0 l₀ le_rfl, h1, h3, h2⟩
  refine macroStart hγ hγ' hr (h3.mono fun ω hω => hω.toExactWalk) h2 (h0 0 (Nat.zero_le _)) (h3.mono fun ω hω => hω.start) ?_ ?_
  · intro hl0 c
    obtain ⟨ω, hω⟩ := h3.exists
    exact hω.no_fwd hl0 c
  · exact fun hl0 c hc => h3.mono fun ω hω => hω.enter hl0 c hc

/-- What the limit of the end of a walk tells about the mark from which it comes. -/
theorem ends_form {y : Ω → 𝔽} {Y : 𝔽} (hy : Tendsto y 𝓥 (𝓝 Y)) (h : ∀ᶠ ω in (𝓥 : Filter Ω), EndsAt (γ ω) r (y ω)) :
    Y ≠ 0 ∧ ∃ (n : ℤ) (σ : ℝ), |n| ≤ 4 ∧ (∃ b : ℤ, σ = b ∧ |b| ≤ 69) ∧
      MarkBack Y n ∧ (n ≠ 0 → ¬AtTriple ((refR ^ n) Y)) ∧
      ∀ᶠ ω in (𝓥 : Filter Ω), AtMark ((refR ^ n) (turn4 (γ ω * σ) (y ω))) := by
  have h' : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : ℕ × (ℕ → Kind) × (ℕ → 𝔽) × (ℕ → Prop), p.1 < 147 ∧
      ExactStart (γ ω) r p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.2.1 p.1 = y ω :=
    h.mono fun ω ⟨l, k, X, sh, h1⟩ => ⟨(l, k, X, sh), h1⟩
  obtain ⟨p, hp⟩ := h'.choice
  obtain ⟨l, k, Z, hM, hZ0, hc, hE, hZ⟩ := extract_start 𝓥 hγ hγ' hr (l := fun ω => (p ω).1) (k := fun ω => (p ω).2.1)
    (X := fun ω => (p ω).2.2.1) (sh := fun ω => (p ω).2.2.2) (hp.mono fun ω hω => hω.1) (hp.mono fun ω hω => hω.2.1)
  have hend : ∀ᶠ ω in (𝓥 : Filter Ω), (p ω).2.2.1 l = y ω := by
    filter_upwards [hp, hc] with ω h1 h2
    rw [← h2.1]
    exact h1.2.2
  have hY : Z l = Y := tendsto_nhds_unique (hZ l le_rfl) (hy.congr' (hend.mono fun ω hω => hω.symm))
  obtain ⟨n, σ, hn, hσ, h1, -, h2, h3⟩ := hM.form
  rw [hY] at h1 h2 hZ0
  refine ⟨hZ0, n, σ, hn, hσ, h1, h2, ?_⟩
  filter_upwards [hE, hend] with ω h4 h5
  rw [← h5, ← h3 (γ ω) r _ _ h4.toExactWalk]
  exact h4.start

end Second

/-- The position of the mark as a time on the orbit of `turn4`. -/
theorem mark_time {n : ℤ} {σ κ α : ℝ} {y : 𝔽} (h : AtMark ((refR ^ n) (turn4 (α ^ 2 * σ) (turn4 (-(κ * α)) y)))) :
    cube ((refR ^ n) y) (α * (κ - α * σ)) = 0 ∧ dcube ((refR ^ n) y) (α * (κ - α * σ)) ≤ 0 := by
  rw [← atMark_turn4]
  rwa [refR_zpow_turn4, refR_zpow_turn4, ← turn4_add, show α ^ 2 * σ + -(κ * α) = -(α * (κ - α * σ)) by ring] at h

theorem StartForm.fwd_end {l l' : ℕ} {k k' : ℕ → Kind} {n : ℤ} {σ σ' : ℝ} (h : StartForm l k n σ) (h' : StartForm l' k' n σ')
    (hn : n ≠ 0) (hσ : σ' = σ + 2) : 0 < l' ∧ k' (l' - 1) = .fwd true := by
  rcases h with h | ⟨-, j, c, hj, -, hs⟩
  · exact absurd h.1 hn
  rcases h' with h' | ⟨-, j', c', hj', hk, hs'⟩
  · exact absurd h'.1 hn
  have key : c' = true ∧ 0 < l' - j' := by
    rw [hs, hs'] at hσ
    cases c <;> cases c' <;> simp only [unitC, cond_true, cond_false] at hσ
    · have h1 : ((l' - j' : ℕ) : ℤ) * (-3) = ((l - j : ℕ) : ℤ) * (-3) + 2 := by exact_mod_cast hσ
      omega
    · have h1 : ((l' - j' : ℕ) : ℤ) * 2 = ((l - j : ℕ) : ℤ) * (-3) + 2 := by exact_mod_cast hσ
      exact ⟨rfl, by omega⟩
    · have h1 : ((l' - j' : ℕ) : ℤ) * (-3) = ((l - j : ℕ) : ℤ) * 2 + 2 := by exact_mod_cast hσ
      omega
    · have h1 : ((l' - j' : ℕ) : ℤ) * 2 = ((l - j : ℕ) : ℤ) * 2 + 2 := by exact_mod_cast hσ
      exact ⟨rfl, by omega⟩
  obtain ⟨rfl, h1⟩ := key
  exact ⟨by omega, hk (l' - 1) (by omega) (by omega)⟩

/-- **Lemma 12 on the sphere.** For all sufficiently small angles `α > 0` and `γ = α²` there is no conflict. -/
theorem eventually_not_config {r : ℝ} (hr : 0 < r) : ∀ᶠ α in 𝓝[>] (0 : ℝ), ¬Config α (α ^ 2) r := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_not] at hcon
  haveI := Filter.frequently_iff_neBot.1 hcon
  obtain ⟨𝓥, hle'⟩ : ∃ 𝓥 : Ultrafilter ℝ, (𝓥 : Filter ℝ) ≤ 𝓝[>] 0 ⊓ 𝓟 {α | Config α (α ^ 2) r} := ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hle : (𝓥 : Filter ℝ) ≤ 𝓝[>] 0 := hle'.trans inf_le_left
  have hα : Tendsto (fun α : ℝ => α) 𝓥 (𝓝 0) := hle.trans nhdsWithin_le_nhds
  have hα' : ∀ᶠ α in (𝓥 : Filter ℝ), 0 < α := hle self_mem_nhdsWithin
  have hγ : Tendsto (fun α : ℝ => α ^ 2) 𝓥 (𝓝 0) := by simpa using hα.pow 2
  have hγ' : ∀ᶠ α in (𝓥 : Filter ℝ), 0 < α ^ 2 := hα'.mono fun α h => by positivity
  have htime : ∀ κ σ : ℝ, Tendsto (fun α : ℝ => κ - α * σ) 𝓥 (𝓝 κ) := fun κ σ => by
    simpa using tendsto_const_nhds.sub (hα.mul_const σ)
  have hturn : ∀ (κ : ℝ) {y : ℝ → 𝔽} {Y : 𝔽}, Tendsto y 𝓥 (𝓝 Y) → Tendsto (fun α => turn4 (-(κ * α)) (y α)) 𝓥 (𝓝 Y) := by
    intro κ y Y hy
    have h1 : Tendsto (fun α : ℝ => -(κ * α)) 𝓥 (𝓝 0) := by simpa using (hα.const_mul κ).neg
    simpa only [turn4_zero] using tendsto_turn4 h1 hy
  have hlim : ∀ {y : ℝ → 𝔽}, (∀ᶠ α in (𝓥 : Filter ℝ), EndsAt (α ^ 2) r (y α)) → ∃ Y, Tendsto y 𝓥 (𝓝 Y) := fun h =>
    exists_limit4 (r := r) 𝓥 (h.mono fun α ⟨l, k, X, sh, _, h1, h2⟩ => h2 ▸ (h1.norm_eq hr.le le_rfl).le)
  have hcase : ∀ᶠ α in (𝓥 : Filter ℝ), Config α (α ^ 2) r := hle'.trans inf_le_right (mem_principal_self _)
  rcases Ultrafilter.eventually_or.1 hcase with h1 | h1
  · -- a long walk
    have h2 : ∀ᶠ α in (𝓥 : Filter ℝ), ∃ p : (ℕ → Kind) × (ℕ → 𝔽) × (ℕ → Prop), ExactWalk (α ^ 2) r 147 p.1 p.2.1 p.2.2 :=
      h1.mono fun α ⟨k, X, sh, h⟩ => ⟨(k, X, sh), h⟩
    obtain ⟨p, hp⟩ := h2.choice
    obtain ⟨l, k, Z, -, h3, h4⟩ := extract_walk 𝓥 (L := 148) (r := r) (l := fun _ => 147) (k := fun α => (p α).1)
      (x := fun α => (p α).2.1) (Eventually.of_forall fun _ => by norm_num) (hp.mono fun α hα i hi => by
        rcases i with - | i
        · exact ((sq_eq_sq₀ (norm_nonneg _) hr.le).1 (hα.norm 0 (by norm_num)).1).le
        · exact ((sq_eq_sq₀ (norm_nonneg _) hr.le).1 (hα.norm i hi).2).le)
    obtain ⟨-, hl, -⟩ := h3.exists
    subst hl
    have h5 : ∀ᶠ α in (𝓥 : Filter ℝ), ExactWalk (α ^ 2) r 147 k (p α).2.1 (p α).2.2 := by
      filter_upwards [hp, h3] with α h6 h7
      exact h6.congr h7.2
    exact lt_irrefl _ (macroWalk hγ hγ' hr h5 h4).length_lt
  rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
  · -- a walk between two marks
    have h2 : ∀ᶠ α in (𝓥 : Filter ℝ), ∃ p : ℕ × (ℕ → Kind) × (ℕ → 𝔽) × (ℕ → Prop), p.1 < 147 ∧ 0 < p.1 ∧
        ExactStart (α ^ 2) r p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ AtMark (p.2.2.1 p.1) ∧ ∀ c, p.2.1 (p.1 - 1) ≠ .bwd c :=
      h1.mono fun α ⟨l, k, X, sh, h⟩ => ⟨(l, k, X, sh), h⟩
    obtain ⟨p, hp⟩ := h2.choice
    obtain ⟨l, k, Z, hM, -, hc, hE, hZ⟩ := extract_start 𝓥 hγ hγ' hr (l := fun α => (p α).1) (k := fun α => (p α).2.1)
      (X := fun α => (p α).2.2.1) (sh := fun α => (p α).2.2.2) (hp.mono fun α hα => hα.1) (hp.mono fun α hα => hα.2.2.1)
    have hend : AtMark (Z l) := by
      refine atMark_of_tendsto ?_ (hZ l le_rfl)
      filter_upwards [hp, hc] with α h3 h4
      rw [← h4.1]
      exact h3.2.2.2.1
    obtain ⟨α, h3, h4, h5⟩ := (hp.and hc).exists
    have hl : 0 < l := h4 ▸ h3.2.1
    rcases hM.cases with h6 | ⟨j, hj1, hj2, h6, -, -⟩
    · obtain ⟨c, h7⟩ := h6 (l - 1) (by omega)
      refine h3.2.2.2.2 c ?_
      rw [h4, h5 _ (by omega), h7]
    · refine hM.no_B_between le_rfl hM.start hend ⟨0, le_rfl, hl, ?_⟩
      rcases h6 with h6 | h6 <;> rw [h6 0 hj1] <;> rfl
  rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
  · -- row A
    obtain ⟨y, hy⟩ := h1.choice
    obtain ⟨Y, hY⟩ := hlim (hy.mono fun α h => h.1)
    obtain ⟨hY0, n, σ₁, -, -, hn, -, h2⟩ := ends_form 𝓥 hγ hγ' hr hY (hy.mono fun α h => h.1)
    obtain ⟨-, n₂, σ₂, -, -, hn₂, -, h3⟩ := ends_form 𝓥 hγ hγ' hr (hturn 1 hY) (hy.mono fun α h => by rw [one_mul]; exact h.2.1)
    obtain ⟨-, n₃, σ₃, -, -, hn₃, -, h4⟩ := ends_form 𝓥 hγ hγ' hr (hturn 3 hY) (hy.mono fun α h => h.2.2)
    obtain rfl := hn.unique hY0 hn₂
    obtain rfl := hn.unique hY0 hn₃
    refine false_of_three (x := fun α => (refR ^ n) (y α)) (((refR ^ n).continuous.tendsto Y).comp hY)
      (fun h5 => hY0 ((map_eq_zero_iff _ (refR ^ n).injective).1 h5)) hα hα' (htime 0 σ₁) (htime 1 σ₂) (htime 3 σ₃) zero_lt_one
      (by norm_num) ?_ (h3.mono fun α h => mark_time h) (h4.mono fun α h => (mark_time h).1)
    exact h2.mono fun α h => mark_time (κ := 0) (by rwa [zero_mul, neg_zero, turn4_zero])
  rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
  · -- row B
    obtain ⟨y, hy⟩ := h1.choice
    obtain ⟨Y, hY⟩ := hlim (hy.mono fun α h => h.1)
    obtain ⟨hY0, n, σ₁, -, -, hn, hnot, h2⟩ := ends_form 𝓥 hγ hγ' hr hY (hy.mono fun α h => h.1)
    obtain ⟨-, n₂, σ₂, -, -, hn₂, -, h3⟩ := ends_form 𝓥 hγ hγ' hr (hturn 1 hY) (hy.mono fun α h => by rw [one_mul]; exact h.2.2)
    obtain ⟨-, n₃, σ₃, -, -, hn₃, -, -⟩ := ends_form 𝓥 hγ hγ' hr ((refR.symm.continuous.tendsto Y).comp hY) (hy.mono fun α h => h.2.1)
    obtain rfl := hn.unique hY0 hn₂
    have h2' : ∀ᶠ α in (𝓥 : Filter ℝ), cube ((refR ^ n) (y α)) (α * (0 - α * σ₁)) = 0 ∧
        dcube ((refR ^ n) (y α)) (α * (0 - α * σ₁)) ≤ 0 := h2.mono fun α h => mark_time (κ := 0) (by
      rwa [zero_mul, neg_zero, turn4_zero])
    have h3' := h3.mono fun α h => mark_time h
    have h4 : AtTriple ((refR ^ n) Y) := atTriple_of_two (x := fun α => (refR ^ n) (y α)) (((refR ^ n).continuous.tendsto Y).comp hY)
      (fun h5 => hY0 ((map_eq_zero_iff _ (refR ^ n).injective).1 h5)) hα hα' (htime 0 σ₁) (htime 1 σ₂) zero_ne_one
      (h2'.mono fun α h => h.1) (h3'.mono fun α h => h.1) (h3'.mono fun α h => h.2) (by
        filter_upwards [h2', h3'] with α h5 h6
        linarith [h5.2, h6.2])
    have hn0 : n = 0 := by
      by_contra h5
      exact hnot h5 h4
    rw [hn0, refR_zpow_zero] at h4
    refine AtTriple.no_markBack (y := refR.symm Y) ?_ hn₃
    rwa [LinearIsometryEquiv.apply_symm_apply]
  · -- row C
    have h2 : ∀ᶠ α in (𝓥 : Filter ℝ), ∃ p : (ℕ × (ℕ → Kind) × (ℕ → 𝔽) × (ℕ → Prop)) × (ℕ × (ℕ → Kind) × (ℕ → 𝔽) × (ℕ → Prop)),
        p.1.1 < 147 ∧ p.2.1 < 147 ∧ ExactStart (α ^ 2) r p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∧
          ExactStart (α ^ 2) r p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧ p.2.2.2.1 p.2.1 = turn4 (-(2 * α ^ 2)) (p.1.2.2.1 p.1.1) ∧
          0 < p.1.1 ∧ (∀ c, p.1.2.1 (p.1.1 - 1) ≠ .bwd c) ∧ (0 < p.2.1 → p.2.2.1 (p.2.1 - 1) ≠ .fwd true) :=
      h1.mono fun α ⟨l, k, X, sh, l', k', X', sh', h⟩ => ⟨((l, k, X, sh), (l', k', X', sh')), h⟩
    obtain ⟨p, hp⟩ := h2.choice
    obtain ⟨l, k, Z, hM, hZ0, hc, hE, hZ⟩ := extract_start 𝓥 hγ hγ' hr (l := fun α => (p α).1.1) (k := fun α => (p α).1.2.1)
      (X := fun α => (p α).1.2.2.1) (sh := fun α => (p α).1.2.2.2) (hp.mono fun α h => h.1) (hp.mono fun α h => h.2.2.1)
    obtain ⟨l', k', Z', hM', -, hc', hE', hZ'⟩ := extract_start 𝓥 hγ hγ' hr (l := fun α => (p α).2.1) (k := fun α => (p α).2.2.1)
      (X := fun α => (p α).2.2.2.1) (sh := fun α => (p α).2.2.2.2) (hp.mono fun α h => h.2.1) (hp.mono fun α h => h.2.2.2.1)
    have hrel : ∀ᶠ α in (𝓥 : Filter ℝ), (p α).2.2.2.1 l' = turn4 (-(2 * α ^ 2)) ((p α).1.2.2.1 l) := by
      filter_upwards [hp, hc, hc'] with α h3 h4 h5
      rw [← h4.1, ← h5.1]
      exact h3.2.2.2.2.1
    have hZZ : Z' l' = Z l := by
      have h3 : Tendsto (fun α : ℝ => -(2 * α ^ 2)) 𝓥 (𝓝 0) := by simpa using (hγ.const_mul 2).neg
      have h4 := tendsto_turn4 h3 (hZ l le_rfl)
      rw [turn4_zero] at h4
      exact tendsto_nhds_unique (hZ' l' le_rfl) (h4.congr' (hrel.mono fun α h => h.symm))
    obtain ⟨n, σ, -, -, hn, hf, hnot, h3⟩ := hM.form
    obtain ⟨n', σ', -, -, hn', hf', -, h3'⟩ := hM'.form
    rw [hZZ] at hn'
    obtain rfl := hn.unique hZ0 hn'
    obtain ⟨α₀, h4, ⟨h5, h6⟩, h7, h8⟩ := (hp.and (hc.and hc')).exists
    have hl : 0 < l := h5 ▸ h4.2.2.2.2.2.1
    have hn0 : n ≠ 0 := by
      rintro rfl
      rcases hf with ⟨-, h9⟩ | ⟨h9, -⟩
      · obtain ⟨c, h10⟩ := h9 (l - 1) (by omega)
        refine h4.2.2.2.2.2.2.1 c ?_
        rw [h5, h6 _ (by omega), h10]
      · exact h9 rfl
    have hσ : σ' ≠ σ + 2 := by
      intro h9
      obtain ⟨h10, h11⟩ := hf.fwd_end hf' hn0 h9
      refine h4.2.2.2.2.2.2.2 (h7 ▸ h10) ?_
      rw [h7, h8 _ (by omega), h11]
    -- the two marks as times on one orbit
    have h9 : ∀ᶠ α in (𝓥 : Filter ℝ), cube ((refR ^ n) ((p α).1.2.2.1 l)) (α ^ 2 * -σ) = 0 ∧
        dcube ((refR ^ n) ((p α).1.2.2.1 l)) (α ^ 2 * -σ) ≤ 0 := by
      filter_upwards [hE] with α h10
      have h11 := h10.start
      rw [h3 _ _ _ _ h10.toExactWalk, refR_zpow_turn4] at h11
      rwa [← atMark_turn4, mul_neg, neg_neg]
    have h9' : ∀ᶠ α in (𝓥 : Filter ℝ), cube ((refR ^ n) ((p α).1.2.2.1 l)) (α ^ 2 * (2 - σ')) = 0 ∧
        dcube ((refR ^ n) ((p α).1.2.2.1 l)) (α ^ 2 * (2 - σ')) ≤ 0 := by
      filter_upwards [hE', hrel] with α h10 h12
      have h11 := h10.start
      rw [h3' _ _ _ _ h10.toExactWalk, h12, refR_zpow_turn4, refR_zpow_turn4, ← turn4_add] at h11
      rwa [← atMark_turn4, show -(α ^ 2 * (2 - σ')) = α ^ 2 * σ' + -(2 * α ^ 2) by ring]
    refine hnot hn0 (atTriple_of_two (x := fun α => (refR ^ n) ((p α).1.2.2.1 l))
      (((refR ^ n).continuous.tendsto (Z l)).comp (hZ l le_rfl))
      (fun h5 => hZ0 ((map_eq_zero_iff _ (refR ^ n).injective).1 h5)) hγ hγ' (s := fun _ => -σ) (t := fun _ => 2 - σ')
      tendsto_const_nhds tendsto_const_nhds (fun h10 => hσ (by linarith)) (h9.mono fun α h => h.1) (h9'.mono fun α h => h.1)
      (h9'.mono fun α h => h.2) ?_)
    filter_upwards [h9, h9'] with α h10 h11
    linarith [h10.2, h11.2]

/-- **Lemma 12, the first three statements.** For all sufficiently small angles `α > 0` and `γ = α²` they hold for all data that are
close enough to the reference data. -/
theorem eventually_separated {r : ℝ} (hr : 0 < r) : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ {a : ℕ} {Ω : Type*} {𝓕 : Filter Ω} {D : Ω → FourData a}
    {S : Set 𝔽}, FourApproach 𝓕 D α (α ^ 2) → (∀ x ∈ S, ‖x‖ ≤ r) → (∀ x ∉ S, r ≤ ‖x‖) → ∀ᶠ ω in 𝓕, (D ω).Separated S := by
  filter_upwards [eventually_not_config hr] with α h
  intro a Ω 𝓕 D S hD hS hS'
  exact FourSettles.separated hD hS hS' hr.le h

/-- There are angles `α, γ > 0` for which the three exclusions hold for all data close to the reference data. -/
theorem exists_separated {r : ℝ} (hr : 0 < r) : ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ {a : ℕ} {Ω : Type*} {𝓕 : Filter Ω} {D : Ω → FourData a}
    {S : Set 𝔽}, FourApproach 𝓕 D α γ → (∀ x ∈ S, ‖x‖ ≤ r) → (∀ x ∉ S, r ≤ ‖x‖) → ∀ᶠ ω in 𝓕, (D ω).Separated S := by
  obtain ⟨α, h, hα⟩ := ((eventually_separated hr).and self_mem_nhdsWithin).exists
  have hα' : 0 < α := hα
  exact ⟨α, α ^ 2, hα', by positivity, h⟩

end Paper4
