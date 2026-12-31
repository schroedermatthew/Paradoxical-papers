import Paper4.RowLimits

/-!
# Paper 4: separation of forced choices in dimension three (Lemma 14)

Near the reference data, walks of forced choices are short and do not join two marks. If this failed for data arbitrarily close to
the reference data, then an ultrafilter would give a walk in the limit, and `LimitWalk` excludes it. For rational data the same holds
for the rational part of the open ball (`lemma14_rational`).
-/

namespace Paper4

open Filter Topology Real
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {Ω : Type*} {𝓤 : Filter Ω} {D : Ω → RowData m} {γ φ : Fin m → ℝ} {r : ℝ} {S : Set 𝔼}

section Chains

variable [𝓤.NeBot] (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)

include hS hS' hr in
/-- Along a directed chain of one color the products with `e` grow like powers of two. -/
theorem Approach.chain (h : Approach 𝓤 D γ φ) {i : Fin m} {n : ℕ} {β : ℕ → Bool} {y : ℕ → Ω → 𝔼} {Y : ℕ → 𝔼}
    (hA : ∀ j < n, ∀ᶠ ω in 𝓤, (D ω).Arrow S i (β j) (y j ω) (y (j + 1) ω)) (hy : ∀ j < n, Tendsto (y j) 𝓤 (𝓝 (Y j))) :
    ∀ j < n, ∑ i' ∈ Finset.range j, |wave (Y i') (φ i)| ≤ |wave (Y j) (φ i)| := by
  have hs := h.small i
  set a : ℕ → Ω → ℝ := fun j ω => (cond (β j) 1 (-1) : ℝ) * ⟪y j ω, (D ω).e i⟫ with hadef
  have hd := fun j hj => h.arrow_depth hS hS' hr (hA j hj)
  have ha : ∀ j < n, Tendsto (a j) 𝓤 (𝓝 (cond (β j) 1 (-1) * wave (Y j) (φ i))) := fun j hj =>
    (h.inner_e i (hy j hj)).const_mul _
  have hb := fun j hj => h.inner_d i (hy j hj)
  have habs : ∀ j < n, (cond (β j) 1 (-1) : ℝ) * wave (Y j) (φ i) = |wave (Y j) (φ i)| := by
    intro j hj
    have h1 := edge_sign hs (hd j hj) (ha j hj) (hb j hj)
    rw [← abs_of_nonneg h1, abs_mul]
    cases β j <;> simp
  have key : ∀ j < n, ∃ err : Ω → ℝ, Tendsto err 𝓤 (𝓝 0) ∧
      ∀ᶠ ω in 𝓤, ∑ i' ∈ Finset.range j, a i' ω - err ω ≤ depth r ((D ω).scale i) (y j ω) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨fun _ => 0, tendsto_const_nhds, (hd 0 hj).mono fun ω hω => ?_⟩
      rw [Finset.sum_range_zero, sub_zero]
      exact hω.nonneg_fst
    | succ j ih =>
      intro hj
      obtain ⟨err, h1, h2⟩ := ih (by omega)
      have h3 : Tendsto (fun ω => err ω - (D ω).δ * ⟪y j ω, (D ω).d i⟫ + 18 * (D ω).scale i) 𝓤 (𝓝 (0 - 0 * dwave (Y j) (φ i) + 18 * 0)) :=
        (h1.sub (hs.tendsto.mul (hb j (by omega)))).add (hs.tendsto_scale.const_mul 18)
      rw [zero_mul, mul_zero, sub_zero, add_zero] at h3
      refine ⟨_, h3, ?_⟩
      filter_upwards [h2, hd j (by omega)] with ω h4 h5
      rw [Finset.sum_range_succ]
      have h6 := h5.lower
      change _ + a j ω + _ - _ ≤ _ at h6
      linarith
  intro j hj
  obtain ⟨err, h1, h2⟩ := key j hj
  rw [← habs j hj]
  have h3 : Tendsto (fun ω => ∑ i' ∈ Finset.range j, a i' ω - err ω + (D ω).δ * ⟪y j ω, (D ω).d i⟫ - 18 * (D ω).scale i) 𝓤
      (𝓝 (∑ i' ∈ Finset.range j, |wave (Y i') (φ i)| - 0 + 0 * dwave (Y j) (φ i) - 18 * 0)) := by
    refine (((tendsto_finsetSum _ fun i' hi' => ?_).sub h1).add (hs.tendsto.mul (hb j hj))).sub (hs.tendsto_scale.const_mul 18)
    have hi : i' < n := (Finset.mem_range.1 hi').trans hj
    rw [← habs i' hi]
    exact ha i' hi
  rw [zero_mul, mul_zero, sub_zero, sub_zero, add_zero] at h3
  refine le_of_tendsto_of_tendsto h3 (ha j hj) ?_
  filter_upwards [h2, hd j hj] with ω h4 h5
  have h6 := h5.other
  change _ - a j ω + _ ≤ _ at h6
  linarith

include hS hS' hr in
/-- No edge enters a mark of its own color. -/
theorem Approach.no_enter (h : Approach 𝓤 D γ φ) {i : Fin m} {b : Bool} {y z : Ω → 𝔼} {Y Z : 𝔼}
    (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S i b (y ω) (z ω)) (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S i (z ω)) (hy : Tendsto y 𝓤 (𝓝 Y))
    (hz : Tendsto z 𝓤 (𝓝 Z)) (hZ : Z ≠ 0) (hγ : 0 < γ i) (hγ' : 4 * γ i < 2 * π) : False := by
  have hs := h.small i
  obtain ⟨h1, h2⟩ := edge_enter hs (h.arrow_depth hS hS' hr hA) (h.mark_depth hS hS' hr hM) ((h.inner_e i hy).const_mul _)
    (h.inner_d i hy) (h.inner_d i hz)
  obtain ⟨h3, h4, -⟩ := mark_limit hs (h.mark_depth hS hS' hr hM) (h.inner_e i hz) (h.inner_d i hz)
  have h5 : wave Y (φ i) = 0 := by
    refine (mul_eq_zero.1 h1).resolve_left ?_
    cases b <;> norm_num
  set s := cond b 2 1 * γ i with hsdef
  have hs0 : 0 < s := by cases b <;> simp only [hsdef, cond_true, cond_false] <;> linarith
  have hs1 : s < 2 * π := by cases b <;> simp only [hsdef, cond_true, cond_false] <;> linarith
  have h6 : Y = turnBy (-(-s)) Z := by
    rw [neg_neg]
    exact h.arrow_limit hA hy hz
  rw [h6, wave_turnBy] at h5
  rw [h6, dwave_turnBy] at h2
  have h7 : cos (φ i - (φ i + -s)) ≠ 1 := by
    rw [show φ i - (φ i + -s) = s by ring]
    exact cos_ne_one_of_lt hs0 hs1
  have h8 := dwave_add h5 h3 h7
  obtain ⟨n, hn⟩ := phase_unique hZ h5 (by linarith) h3 h4
  exact h7 ((cos_eq_one_iff _).2 ⟨n, hn.symm⟩)

end Chains

section Limit

/-- The positions of the vertices of a walk. -/
noncomputable def posA (γ : Fin m → ℝ) (c : ℕ → Fin m) (b f : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => posA γ c b f k + cond (f k) 1 (-1) * (cond (b k) 2 1 * γ (c k))

variable [𝓤.NeBot] (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)
  {l : ℕ} {x : Ω → ℕ → 𝔼} {c : ℕ → Fin m} {b f : ℕ → Bool} {X : ℕ → 𝔼}

/-- All vertices come from the first one by rotations about the axis. -/
theorem Approach.position (h : Approach 𝓤 D γ φ) (hW : ∀ᶠ ω in 𝓤, (D ω).Walk S l (x ω) c b f)
    (hX : ∀ k ≤ l, Tendsto (fun ω => x ω k) 𝓤 (𝓝 (X k))) (k : ℕ) : k ≤ l → X k = turnBy (-posA γ c b f k) (X 0) := by
  induction k with
  | zero => intro _; rw [posA, neg_zero, turnBy_zero]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    rcases hf : f k with _ | _
    · have h2 := h.arrow_limit (hW.mono fun ω hω => hω.bwd k (by omega) hf) (hX (k + 1) hk) (hX k (by omega))
      rw [h2, h1, ← turnBy_add, posA, hf]
      congr 2
      simp only [cond_false]
      ring
    · have h2 := h.arrow_limit (hW.mono fun ω hω => hω.fwd k (by omega) hf) (hX k (by omega)) (hX (k + 1) hk)
      have h3 : X (k + 1) = turnBy (-(cond (b k) 2 1 * γ (c k))) (X k) := by
        rw [h2, ← turnBy_add, neg_add_cancel, turnBy_zero]
      rw [h3, h1, ← turnBy_add, posA, hf]
      congr 2
      simp only [cond_true]
      ring

include hS hS' hr in
/-- **The limit of forced walks** satisfies the axioms of `LimitWalk`. -/
theorem Approach.isLimitWalk (h : Approach 𝓤 D γ φ) (hW : ∀ᶠ ω in 𝓤, (D ω).Walk S l (x ω) c b f)
    (hX : ∀ k ≤ l, Tendsto (fun ω => x ω k) 𝓤 (𝓝 (X k))) (hX0 : X 0 ≠ 0) (hγ : ∀ i, 0 < γ i) (hγ' : ∀ i, γ i ≤ 1 / 2) :
    IsLimitWalk l c f b (X 0) (posA γ c b f) γ φ
      fun i k => Shallow 𝓤 D r i fun ω => x ω k := by
  have hpos := h.position hW hX
  have hw : ∀ k ≤ l, ∀ a, wave (X k) a = wave (X 0) (a + posA γ c b f k) := fun k hk a => by
    rw [hpos k hk, wave_turnBy]
  have hdw : ∀ k ≤ l, ∀ a, dwave (X k) a = dwave (X 0) (a + posA γ c b f k) := fun k hk a => by
    rw [hpos k hk, dwave_turnBy]
  have hF : ∀ k < l, f k = true → ∀ᶠ ω in 𝓤, (D ω).Arrow S (c k) (b k) (x ω k) (x ω (k + 1)) := fun k hk hf =>
    hW.mono fun ω hω => hω.fwd k hk hf
  have hB : ∀ k < l, f k = false → ∀ᶠ ω in 𝓤, (D ω).Arrow S (c k) (b k) (x ω (k + 1)) (x ω k) := fun k hk hf =>
    hW.mono fun ω hω => hω.bwd k hk hf
  have hc0 : ∀ t : Bool, (cond t 1 (-1) : ℝ) ≠ 0 := fun t => by cases t <;> norm_num
  refine ⟨hX0, fun k _ => rfl, fun k hk i hi => ?_, fun k hk hf hsh => ?_, fun k hk hf hsh => ?_, fun k hk hck hf hf' => ?_,
    fun k hk hck hf => ?_, fun u hu hrun => ?_⟩
  · -- shallow points
    rcases hf : f k with _ | _
    · have h1 := h.arrow_depth hS hS' hr (hB k hk hf)
      obtain ⟨C, h2⟩ := edge_bounded (h.small _) h1 ((h.inner_e _ (hX (k + 1) hk)).const_mul _) (h.inner_d _ (hX (k + 1) hk))
      exact ⟨h.shallow hi (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_snd, hω.2.2⟩),
        h.shallow hi (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_fst, hω.2.1⟩)⟩
    · have h1 := h.arrow_depth hS hS' hr (hF k hk hf)
      obtain ⟨C, h2⟩ := edge_bounded (h.small _) h1 ((h.inner_e _ (hX k hk.le)).const_mul _) (h.inner_d _ (hX k hk.le))
      exact ⟨h.shallow hi (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_fst, hω.2.1⟩),
        h.shallow hi (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_snd, hω.2.2⟩)⟩
  · have h1 := edge_shallow (h.small _) (h.arrow_depth hS hS' hr (hF k hk hf)) ((h.inner_e _ (hX k hk.le)).const_mul _)
      (h.inner_d _ (hX k hk.le)) (tendsto_div_of_shallow (h.small (c k)).tendsto hsh)
    rw [← hw k hk.le, ← hdw k hk.le]
    exact ⟨(mul_eq_zero.1 h1.1).resolve_left (hc0 _), h1.2⟩
  · have h1 := edge_shallow (h.small _) (h.arrow_depth hS hS' hr (hB k hk hf)) ((h.inner_e _ (hX (k + 1) hk)).const_mul _)
      (h.inner_d _ (hX (k + 1) hk)) (tendsto_div_of_shallow (h.small (c k)).tendsto hsh)
    rw [← hw (k + 1) hk, ← hdw (k + 1) hk]
    exact ⟨(mul_eq_zero.1 h1.1).resolve_left (hc0 _), h1.2⟩
  · -- two arms meet
    obtain ⟨ω₀, hω₀⟩ := hW.exists
    have hbb := hω₀.meet k hk hck hf hf'
    have h1 := edge_sign (h.small _) (h.arrow_depth hS hS' hr (hF k (by omega) hf)) ((h.inner_e _ (hX k (by omega))).const_mul _)
      (h.inner_d _ (hX k (by omega)))
    have h2 := edge_sign (h.small _) (h.arrow_depth hS hS' hr (hB (k + 1) hk hf')) ((h.inner_e _ (hX (k + 2) hk)).const_mul _)
      (h.inner_d _ (hX (k + 2) hk))
    rw [hw k (by omega)] at h1
    rw [hw (k + 2) hk, hck, hbb] at h2
    have h3 : posA γ c b f (k + 1) = posA γ c b f k + cond (b k) 2 1 * γ (c k) := by
      rw [posA, hf, cond_true, one_mul]
    have h4 : posA γ c b f (k + 2) = posA γ c b f (k + 1) - cond (!b k) 2 1 * γ (c k) := by
      rw [posA, hf', cond_false, hck, hbb]
      ring
    rcases hbk : b k with _ | _
    · rw [hbk] at h1 h2 h3 h4
      simp only [Bool.not_false, cond_true, cond_false] at h1 h2 h3 h4
      rw [show φ (c k) + posA γ c b f (k + 1) - 2 * γ (c k) = φ (c k) + posA γ c b f (k + 2) by rw [h4]; ring,
        show φ (c k) + posA γ c b f (k + 1) - γ (c k) = φ (c k) + posA γ c b f k by rw [h3]; ring]
      constructor <;> linarith
    · rw [hbk] at h1 h2 h3 h4
      simp only [Bool.not_true, cond_true, cond_false] at h1 h2 h3 h4
      rw [show φ (c k) + posA γ c b f (k + 1) - 2 * γ (c k) = φ (c k) + posA γ c b f k by rw [h3]; ring,
        show φ (c k) + posA γ c b f (k + 1) - γ (c k) = φ (c k) + posA γ c b f (k + 2) by rw [h4]; ring]
      constructor <;> linarith
  · obtain ⟨ω₀, hω₀⟩ := hW.exists
    exact hω₀.turn k hk hck hf
  · -- seventeen steps in one direction
    have hγu := hγ (c u)
    rcases hf : f u with _ | _
    · have hrun' : ∀ j < 17, c (u + (16 - j)) = c u ∧ f (u + (16 - j)) = false := fun j hj => by
        have := hrun (16 - j) (by omega)
        rwa [hf] at this
      have hch := h.chain hS hS' hr (i := c u) (n := 17) (β := fun j => b (u + (16 - j))) (y := fun j ω => x ω (u + (17 - j)))
        (Y := fun j => X (u + (17 - j))) (fun j hj => by
          have h1 := hB (u + (16 - j)) (by omega) (hrun' j hj).2
          rw [(hrun' j hj).1, show u + (16 - j) + 1 = u + (17 - j) by omega] at h1
          rwa [show 17 - (j + 1) = 16 - j by omega]) fun j hj => hX _ (by omega)
      refine hX0 (no_long_run (θ := φ (c u) + posA γ c b f (u + 17)) hγu (hγ' _)
        (n := fun j => (posA γ c b f (u + (17 - j)) - posA γ c b f (u + 17)) / γ (c u)) (fun j hj => ?_) fun j hj => ?_)
      · have h1 : posA γ c b f (u + (17 - j)) = posA γ c b f (u + (17 - (j + 1))) - cond (b (u + (16 - j))) 2 1 * γ (c u) := by
          rw [show u + (17 - j) = u + (16 - j) + 1 by omega, posA, (hrun' j (by omega)).2, (hrun' j (by omega)).1,
            show 17 - (j + 1) = 16 - j by omega, cond_false]
          ring
        rw [h1]
        rcases b (u + (16 - j)) with _ | _
        · left
          simp only [cond_false]
          field_simp
          ring
        · right
          simp only [cond_true]
          field_simp
          ring
      · have h1 : ∀ j ≤ 16, wave (X 0) (φ (c u) + posA γ c b f (u + 17) + γ (c u) *
            ((posA γ c b f (u + (17 - j)) - posA γ c b f (u + 17)) / γ (c u))) = wave (X (u + (17 - j))) (φ (c u)) := by
          intro j hj
          rw [hw (u + (17 - j)) (by omega), mul_div_cancel₀ _ hγu.ne']
          congr 1
          ring
        have h2 := hch j (by omega)
        rw [h1 j hj, Finset.sum_congr rfl fun i hi => by rw [h1 i (by have := Finset.mem_range.1 hi; omega)]]
        exact h2
    · have hrun' : ∀ j < 17, c (u + j) = c u ∧ f (u + j) = true := fun j hj => by
        have := hrun j hj
        rwa [hf] at this
      have hch := h.chain hS hS' hr (i := c u) (n := 17) (β := fun j => b (u + j)) (y := fun j ω => x ω (u + j))
        (Y := fun j => X (u + j)) (fun j hj => by
          have h1 := hF (u + j) (by omega) (hrun' j hj).2
          rwa [(hrun' j hj).1] at h1) fun j hj => hX _ (by omega)
      refine hX0 (no_long_run (θ := φ (c u) + posA γ c b f u) hγu (hγ' _)
        (n := fun j => (posA γ c b f (u + j) - posA γ c b f u) / γ (c u)) (fun j hj => ?_) fun j hj => ?_)
      · have h1 : posA γ c b f (u + (j + 1)) = posA γ c b f (u + j) + cond (b (u + j)) 2 1 * γ (c u) := by
          rw [← add_assoc, posA, (hrun' j (by omega)).2, (hrun' j (by omega)).1, cond_true, one_mul]
        rw [h1]
        rcases b (u + j) with _ | _
        · left
          simp only [cond_false]
          field_simp
          ring
        · right
          simp only [cond_true]
          field_simp
          ring
      · have h1 : ∀ j ≤ 16, wave (X 0) (φ (c u) + posA γ c b f u + γ (c u) *
            ((posA γ c b f (u + j) - posA γ c b f u) / γ (c u))) = wave (X (u + j)) (φ (c u)) := by
          intro j hj
          rw [hw (u + j) (by omega), mul_div_cancel₀ _ hγu.ne']
          congr 1
          ring
        have h2 := hch j (by omega)
        rw [h1 j hj, Finset.sum_congr rfl fun i hi => by rw [h1 i (by have := Finset.mem_range.1 hi; omega)]]
        exact h2

include hS hS' hr in
/-- **The limit of a mark.** -/
theorem Approach.isLimitMark (h : Approach 𝓤 D γ φ) (hW : ∀ᶠ ω in 𝓤, (D ω).Walk S l (x ω) c b f)
    (hX : ∀ k ≤ l, Tendsto (fun ω => x ω k) 𝓤 (𝓝 (X k))) (hX0 : X 0 ≠ 0) (hγ : ∀ i, 0 < γ i) (hγ' : ∀ i, 4 * γ i < 2 * π)
    {i : Fin m} {k : ℕ} (hk : k ≤ l) (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S i (x ω k)) :
    IsLimitMark l c (X 0) (posA γ c b f) φ
      (fun i k => Shallow 𝓤 D r i fun ω => x ω k) i k := by
  have hpos := h.position hW hX
  have hXk : X k ≠ 0 := by
    rw [hpos k hk]
    intro h1
    exact hX0 ((map_eq_zero_iff _ (turnBy _).injective).1 h1)
  obtain ⟨h1, h2, C, h3⟩ := mark_limit (h.small i) (h.mark_depth hS hS' hr hM) (h.inner_e i (hX k hk)) (h.inner_d i (hX k hk))
  refine ⟨?_, fun i' hi' => h.shallow hi' ((h.mark_depth hS hS' hr hM).and h3 |>.mono fun ω hω => ⟨hω.1.nonneg, hω.2⟩),
    fun hkl hc => ?_, fun k' hk' hkl hc => ?_⟩
  · rw [← wave_turnBy, ← dwave_turnBy, ← hpos k hk]
    exact ⟨h1, h2⟩
  · rcases hf : f k with _ | _
    · refine h.no_enter hS hS' hr ?_ hM (hX (k + 1) hkl) (hX k hk) hXk (hγ i) (hγ' i) (b := b k)
      exact hW.mono fun ω hω => hc ▸ hω.bwd k hkl hf
    · obtain ⟨ω, h4, h5⟩ := (hW.and hM).exists
      have h6 := h4.fwd k hkl hf
      rw [hc] at h6
      exact h5.2 _ _ h6.eq h6.snd
  · subst hk'
    rcases hf : f k' with _ | _
    · obtain ⟨ω, h4, h5⟩ := (hW.and hM).exists
      have h6 := h4.bwd k' hkl hf
      rw [hc] at h6
      exact h5.2 _ _ h6.eq h6.snd
    · refine h.no_enter hS hS' hr ?_ hM (hX k' (by omega)) (hX (k' + 1) hk) hXk (hγ i) (hγ' i) (b := b k')
      exact hW.mono fun ω hω => hc ▸ hω.fwd k' hkl hf

end Limit

section Final

omit 𝓤 in
theorem _root_.Ultrafilter.exists_const {α : Type*} [Finite α] (𝓥 : Ultrafilter Ω) (u : Ω → α) :
    ∃ a, ∀ᶠ ω in (𝓥 : Filter Ω), u ω = a := by
  obtain ⟨a, ha⟩ := (𝓥.map u).eq_pure_of_finite
  refine ⟨a, ?_⟩
  have h1 : ({a} : Set α) ∈ 𝓥.map u := by
    rw [ha]
    exact Ultrafilter.mem_pure.2 rfl
  exact Ultrafilter.mem_map.1 h1

theorem exists_limit (𝓥 : Ultrafilter Ω) {y : Ω → 𝔼} (h : ∀ᶠ ω in (𝓥 : Filter Ω), ‖y ω‖ ≤ r) :
    ∃ Y, Tendsto y 𝓥 (𝓝 Y) := by
  obtain ⟨Y, -, hY⟩ := (isCompact_closedBall (0 : 𝔼) r).ultrafilter_le_nhds (𝓥.map y) (by
    rw [le_principal_iff]
    exact h.mono fun ω hω => mem_closedBall_zero_iff.2 hω)
  exact ⟨Y, hY⟩

theorem RowData.Walk.mem {D : RowData m} {l : ℕ} {x : ℕ → 𝔼} {c : ℕ → Fin m} {b f : ℕ → Bool} (h : D.Walk S l x c b f)
    (hl : 0 < l) {k : ℕ} (hk : k ≤ l) : x k ∈ S := by
  rcases hk.lt_or_eq with hk | rfl
  · rcases hf : f k with _ | _
    · exact (h.bwd k hk hf).snd
    · exact (h.fwd k hk hf).fst
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases hf : f k with _ | _
    · exact (h.bwd k (Nat.lt_succ_self k) hf).fst
    · exact (h.fwd k (Nat.lt_succ_self k) hf).snd

theorem RowData.Walk.congr {D : RowData m} {l : ℕ} {x : ℕ → 𝔼} {c c' : ℕ → Fin m} {b b' f f' : ℕ → Bool} (h : D.Walk S l x c b f)
    (h' : ∀ k < l, c k = c' k ∧ b k = b' k ∧ f k = f' k) : D.Walk S l x c' b' f' where
  fwd := fun k hk hf => by
    obtain ⟨h1, h2, h3⟩ := h' k hk
    rw [← h1, ← h2]
    exact h.fwd k hk (h3.trans hf)
  bwd := fun k hk hf => by
    obtain ⟨h1, h2, h3⟩ := h' k hk
    rw [← h1, ← h2]
    exact h.bwd k hk (h3.trans hf)
  turn := fun k hk hc hf => by
    obtain ⟨h1, h2, h3⟩ := h' k (by omega)
    obtain ⟨h4, h5, h6⟩ := h' (k + 1) hk
    rw [← h6]
    exact h.turn k hk (h4.trans (hc.trans h1.symm)) (h3.trans hf)
  meet := fun k hk hc hf hf' => by
    obtain ⟨h1, h2, h3⟩ := h' k (by omega)
    obtain ⟨h4, h5, h6⟩ := h' (k + 1) hk
    rw [← h5, ← h2]
    exact h.meet k hk (h4.trans (hc.trans h1.symm)) (h3.trans hf) (h6.trans hf')

theorem Angles.le_half {W : ℕ} (ha : Angles m W γ φ) (hW : 10 ≤ W) (i : Fin m) : γ i ≤ 1 / 2 := by
  have hm : (1 : ℝ) ≤ m := by
    have := i.pos
    exact_mod_cast this
  have h1 := ha.top i
  have h2 := ha.pos i
  have h3 : (10 : ℝ) ≤ W := by exact_mod_cast hW
  have h4 : 2 * π / m ≤ 2 * π := div_le_self (by positivity) hm
  have h5 := pi_le_four
  nlinarith

/-- **Lemma 14 (separation of forced choices).** Let the data approach the reference data, with `δ → 0` and `t < δ ^ 2`. Then
eventually there is no walk of forced choices of length `W`, and no walk joins two marks. In particular no point carries two marks.
The set `S` may be any set between the open and the closed ball. -/
theorem lemma14 {W : ℕ} (hWm : W = walkBound m + 1) (ha : Angles m W γ φ) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖)
    (hr : 0 < r) {𝓕 : Filter Ω} (h : Approach 𝓕 D γ φ) :
    ∀ᶠ ω in 𝓕, (∀ x c b f, ¬(D ω).Walk S W x c b f) ∧ ∀ l x c b f i j, (D ω).Walk S l x c b f → (D ω).Marked S i (x 0) →
      (D ω).Marked S j (x l) → l = 0 ∧ i = j := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝓥 h𝓥 => ?_
  by_contra hcon
  have hU := h.mono h𝓥
  -- bad walks of length at most `W`
  have hbad : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ w : (ℕ → 𝔼) × ℕ × (ℕ → Fin m) × (ℕ → Bool) × (ℕ → Bool) × Option (Fin m × Fin m),
      w.2.1 ≤ W ∧ (D ω).Walk S w.2.1 w.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 ∧ (∀ k ≤ w.2.1, w.1 k ∈ S) ∧
      (w.2.1 = W ∧ w.2.2.2.2.2 = none ∨ ∃ i j, w.2.2.2.2.2 = some (i, j) ∧ (D ω).Marked S i (w.1 0) ∧
        (D ω).Marked S j (w.1 w.2.1) ∧ ¬(w.2.1 = 0 ∧ i = j)) := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hcon] with ω hω
    by_cases hA : ∃ x c b f, (D ω).Walk S W x c b f
    · obtain ⟨x, c, b, f, hw⟩ := hA
      exact ⟨(x, W, c, b, f, none), le_rfl, hw, fun k hk => hw.mem (by omega) hk, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at hA
      have hB : ∃ l x c b f i j, (D ω).Walk S l x c b f ∧ (D ω).Marked S i (x 0) ∧ (D ω).Marked S j (x l) ∧ ¬(l = 0 ∧ i = j) := by
        by_contra hB
        refine hω ⟨hA, fun l x c b f i j h1 h2 h3 => ?_⟩
        by_contra h4
        exact hB ⟨l, x, c, b, f, i, j, h1, h2, h3, h4⟩
      obtain ⟨l, x, c, b, f, i, j, h1, h2, h3, h4⟩ := hB
      have hl : l ≤ W := by
        by_contra h5
        exact hA x c b f (h1.mono (by omega))
      refine ⟨(x, l, c, b, f, some (i, j)), hl, h1, fun k hk => ?_, Or.inr ⟨i, j, rfl, h2, h3, h4⟩⟩
      rcases Nat.eq_zero_or_pos l with rfl | h5
      · rw [Nat.le_zero.1 hk]
        exact h2.1
      · exact h1.mem h5 hk
  obtain ⟨w, hw⟩ := hbad.choice
  -- the discrete data are constant along the ultrafilter
  obtain ⟨l₀, hl₀⟩ := 𝓥.exists_const fun ω => (⟨min (w ω).2.1 W, by omega⟩ : Fin (W + 1))
  obtain ⟨o, ho⟩ := 𝓥.exists_const fun ω => (w ω).2.2.2.2.2
  choose c hc using fun k => 𝓥.exists_const fun ω => (w ω).2.2.1 k
  choose b hb using fun k => 𝓥.exists_const fun ω => (w ω).2.2.2.1 k
  choose f hf using fun k => 𝓥.exists_const fun ω => (w ω).2.2.2.2.1 k
  set l : ℕ := l₀.val with hl
  have hlW : l ≤ W := Nat.lt_succ_iff.1 l₀.is_lt
  have hlen : ∀ᶠ ω in (𝓥 : Filter Ω), (w ω).2.1 = l := by
    filter_upwards [hl₀, hw] with ω h1 h2
    have h3 : min (w ω).2.1 W = l := congrArg Fin.val h1
    rwa [min_eq_left h2.1] at h3
  have hwalk : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Walk S l (w ω).1 c b f := by
    have h1 : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ k ∈ Finset.range l, (w ω).2.2.1 k = c k ∧ (w ω).2.2.2.1 k = b k ∧
        (w ω).2.2.2.2.1 k = f k := (Filter.eventually_all_finset _).2 fun k _ => (hc k).and ((hb k).and (hf k))
    filter_upwards [h1, hw, hlen] with ω h2 h3 h4
    have h5 := h3.2.1
    rw [h4] at h5
    exact h5.congr fun k hk => h2 k (Finset.mem_range.2 hk)
  have hlim : ∀ k, ∃ Y, k ≤ l → Tendsto (fun ω => (w ω).1 k) 𝓥 (𝓝 Y) := by
    intro k
    by_cases hk : k ≤ l
    · obtain ⟨Y, hY⟩ := exists_limit (r := r) 𝓥 (y := fun ω => (w ω).1 k) (by
        filter_upwards [hw, hlen] with ω h1 h2
        exact hS _ (h1.2.2.1 k (h2.symm ▸ hk)))
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose X hX using hlim
  have hγ := ha.pos
  have h4γ := ha.lt_two_pi
  have hWm' : ∀ _ : Fin m, 10 ≤ W := fun i => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i.pos; omega⟩
    rw [hWm, walkBound]
    omega
  have hγ2 : ∀ i, γ i ≤ 1 / 2 := fun i => ha.le_half (hWm' i) i
  have hne : ∀ {Y : 𝔼}, ‖Y‖ ^ 2 = r ^ 2 → Y ≠ 0 := by
    rintro Y h1 rfl
    rw [norm_zero, zero_pow two_ne_zero] at h1
    exact (pow_pos hr 2).ne h1
  have hX0 : 0 < l → X 0 ≠ 0 := by
    intro hl0
    rcases hf0 : f 0 with _ | _
    · have h1 := hU.arrow_depth hS hS' hr.le (hwalk.mono fun ω hω => hω.bwd 0 hl0 hf0)
      obtain ⟨C, h2⟩ := edge_bounded (hU.small _) h1 ((hU.inner_e _ (hX 1 hl0)).const_mul _) (hU.inner_d _ (hX 1 hl0))
      exact hne (hU.norm_limit _ (hX 0 (Nat.zero_le _)) (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_snd, hω.2.2⟩))
    · have h1 := hU.arrow_depth hS hS' hr.le (hwalk.mono fun ω hω => hω.fwd 0 hl0 hf0)
      obtain ⟨C, h2⟩ := edge_bounded (hU.small _) h1 ((hU.inner_e _ (hX 0 (Nat.zero_le _))).const_mul _)
        (hU.inner_d _ (hX 0 (Nat.zero_le _)))
      exact hne (hU.norm_limit _ (hX 0 (Nat.zero_le _)) (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_fst, hω.2.1⟩))
  rcases o with _ | ⟨i, j⟩
  · -- a walk of length `W`
    obtain ⟨ω, h1, h2, h3⟩ := (hw.and (ho.and hlen)).exists
    have h4 : l = W := by
      rcases h1.2.2.2 with h4 | ⟨i, j, h4, -⟩
      · exact h3.symm.trans h4.1
      · rw [h2] at h4
        exact absurd h4 (by simp)
    have h5 := hU.isLimitWalk hS hS' hr.le hwalk hX (hX0 (by omega)) hγ hγ2
    have h6 := h5.length_le ha hlW m le_rfl 0 l (Nat.zero_le _) le_rfl fun k _ _ => (c k).is_lt
    omega
  · -- a walk between two marks
    have h1 : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Marked S i ((w ω).1 0) ∧ (D ω).Marked S j ((w ω).1 l) ∧ ¬(l = 0 ∧ i = j) := by
      filter_upwards [hw, ho, hlen] with ω h1 h2 h3
      rcases h1.2.2.2 with h4 | ⟨i', j', h4, h5, h6, h7⟩
      · rw [h2] at h4
        exact absurd h4.2 (by simp)
      · rw [h2] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
        rw [h3] at h6 h7
        exact ⟨h5, h6, h7⟩
    have hX0' : X 0 ≠ 0 := by
      obtain ⟨-, -, C, h2⟩ := mark_limit (hU.small i) (hU.mark_depth hS hS' hr.le (h1.mono fun _ hω => hω.1))
        (hU.inner_e i (hX 0 (Nat.zero_le _))) (hU.inner_d i (hX 0 (Nat.zero_le _)))
      exact hne (hU.norm_limit _ (hX 0 (Nat.zero_le _))
        ((hU.mark_depth hS hS' hr.le (h1.mono fun _ hω => hω.1)).and h2 |>.mono fun ω hω => ⟨hω.1.nonneg, hω.2⟩))
    have h2 := hU.isLimitWalk hS hS' hr.le hwalk hX hX0' hγ hγ2
    have h3 := hU.isLimitMark hS hS' hr.le hwalk hX hX0' hγ h4γ (Nat.zero_le l) (h1.mono fun _ hω => hω.1)
    have h4 := hU.isLimitMark hS hS' hr.le hwalk hX hX0' hγ h4γ le_rfl (h1.mono fun _ hω => hω.2.1)
    obtain ⟨ω, h5⟩ := h1.exists
    exact h5.2.2 (h2.no_two_marks ha hlW h3 h4)

/-- For rational data all inverse images of a rational point are rational. -/
theorem RowData.mem_ratPoints_of_act {D : RowData m}
    (hD : ∀ i b, D.U i b ∈ ratRotations 3 ∧ D.scale i • D.vec i b ∈ ratPoints (Fin 3)) (i : Fin m) (b : Bool) (x : 𝔼)
    (h : D.act i b x ∈ ratPoints (Fin 3)) : x ∈ ratPoints (Fin 3) := by
  refine ((hD i b).1.2 x).1 ?_
  have h1 := ratPoints_sub h (hD i b).2
  rwa [RowData.act, add_sub_cancel_right] at h1

/-- If so, then a walk of forced choices in the rational part of `S` is one in `S`. -/
theorem RowData.Walk.of_rational {D : RowData m} (hD : ∀ i b x, D.act i b x ∈ ratPoints (Fin 3) → x ∈ ratPoints (Fin 3))
    {l : ℕ} {x : ℕ → 𝔼} {c : ℕ → Fin m} {b f : ℕ → Bool} (h : D.Walk (S ∩ ratPoints (Fin 3)) l x c b f) : D.Walk S l x c b f := by
  have arrow : ∀ {i b y z}, D.Arrow (S ∩ ratPoints (Fin 3)) i b y z → D.Arrow S i b y z := fun ha =>
    ⟨ha.eq, ha.fst.1, ha.snd.1, fun w hw hwS => ha.other w hw ⟨hwS, hD _ _ w (hw ▸ ha.fst.2)⟩⟩
  exact ⟨fun k hk hf => arrow (h.fwd k hk hf), fun k hk hf => arrow (h.bwd k hk hf), h.turn, h.meet⟩

/-- In the same way a mark in the rational part of `S` is one in `S`. -/
theorem RowData.Marked.of_rational {D : RowData m} (hD : ∀ i b x, D.act i b x ∈ ratPoints (Fin 3) → x ∈ ratPoints (Fin 3))
    {i : Fin m} {y : 𝔼} (h : D.Marked (S ∩ ratPoints (Fin 3)) i y) : D.Marked S i y :=
  ⟨h.1.1, fun b w hw hwS => h.2 b w hw ⟨hwS, hD _ _ w (hw ▸ h.1.2)⟩⟩

/-- **Lemma 14, the last sentence.** For rational data, with rotations in `SO_3(ℚ)` and translation parts in `ℚ³`, the same holds
for the rational part of the open ball, since then all inverse images of a rational point are rational. -/
theorem lemma14_rational {W : ℕ} (hWm : W = walkBound m + 1) (ha : Angles m W γ φ) (hr : 0 < r) {𝓕 : Filter Ω}
    (h : Approach 𝓕 D γ φ) :
    ∀ᶠ ω in 𝓕, (∀ i b, (D ω).U i b ∈ ratRotations 3 ∧ (D ω).scale i • (D ω).vec i b ∈ ratPoints (Fin 3)) →
      (∀ x c b f, ¬(D ω).Walk (Metric.ball 0 r ∩ ratPoints (Fin 3)) W x c b f) ∧
      ∀ l x c b f i j, (D ω).Walk (Metric.ball 0 r ∩ ratPoints (Fin 3)) l x c b f →
        (D ω).Marked (Metric.ball 0 r ∩ ratPoints (Fin 3)) i (x 0) →
        (D ω).Marked (Metric.ball 0 r ∩ ratPoints (Fin 3)) j (x l) → l = 0 ∧ i = j := by
  filter_upwards [lemma14 (S := Metric.ball 0 r) hWm ha (fun x hx => (mem_ball_zero_iff.1 hx).le)
    (fun x hx => not_lt.1 fun h1 => hx (mem_ball_zero_iff.2 h1)) hr h] with ω hω hrat
  have hD := RowData.mem_ratPoints_of_act hrat
  exact ⟨fun x c b f hw => hω.1 x c b f (hw.of_rational hD), fun l x c b f i j hw hi hj =>
    hω.2 l x c b f i j (hw.of_rational hD) (hi.of_rational hD) (hj.of_rational hD)⟩

end Final

end Paper4
