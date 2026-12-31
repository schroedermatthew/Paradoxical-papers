import Paper11.CantorTools
import Paper11.Numbers
import Paper11.StoneLine
import Paper11.TorusCover
import Mathlib.Algebra.Module.Hom
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Paper 11, Lemma 3 (Section 4.2): a Cantor space with a minimal homeomorphism

The space `P` is the square of the Stone space of the interval algebra over the countable field `K`. The homeomorphism `Λ` is induced by the
rotations by `α₁` and `α₂` in the two coordinates. On a rectangle with side lengths `x`, `y` the mass is `x * y`, and the charges are
`π₁ x • π₂ y`, where `π₁ 1 = 1`, `π₁ (t τ n) = 0`, `π₂ (t τ n) = (n + 1)² e_τ` and `π₂ 1` is the prescribed total.

`Base 𝓕` collects the objects of the lemma. The text needs the totals `0` and `-d 1`; here there is a charge `μ c` for every total `c`.
-/

namespace Paper11

open Set Function TopologicalSpace Paper3 Paper3.MinimalCenter

variable {𝓕 : Type} [Fintype 𝓕] [DecidableEq 𝓕] (N : Numbers 𝓕)

namespace Numbers

/-- The map `π₁`. -/
noncomputable def π₁ : N.K →ₗ[ℚ] ℚ := (N.exists_map ℚ 1 fun _ _ => 0).choose
theorem π₁_one : N.π₁ 1 = 1 := (N.exists_map ℚ 1 fun _ _ => 0).choose_spec.1
theorem π₁_t (τ : 𝓕) (n : ℕ) : N.π₁ (N.t τ n) = 0 := (N.exists_map ℚ 1 fun _ _ => 0).choose_spec.2 τ n

/-- The map `π₂` for the total `c`. -/
noncomputable def π₂ (c : 𝓕 → ℚ) : N.K →ₗ[ℚ] (𝓕 → ℚ) := (N.exists_map (𝓕 → ℚ) c fun τ n => Pi.single τ (((n : ℚ) + 1) ^ 2)).choose
theorem π₂_one (c : 𝓕 → ℚ) : N.π₂ c 1 = c := (N.exists_map (𝓕 → ℚ) c fun τ n => Pi.single τ (((n : ℚ) + 1) ^ 2)).choose_spec.1
theorem π₂_t (c : 𝓕 → ℚ) (τ : 𝓕) (n : ℕ) : N.π₂ c (N.t τ n) = Pi.single τ (((n : ℚ) + 1) ^ 2) :=
  (N.exists_map (𝓕 → ℚ) c fun τ n => Pi.single τ (((n : ℚ) + 1) ^ 2)).choose_spec.2 τ n

theorem π₁_rat (q : ℚ) : N.π₁ (q : N.K) = q := by
  have h1 : (q : N.K) = q • (1 : N.K) := by rw [Rat.smul_def, mul_one]
  rw [h1, map_smul, π₁_one, smul_eq_mul, mul_one]

/-- The space `P` of Lemma 3. -/
abbrev P := Line N.K × Line N.K

/-- The mass on `P`: the area. -/
noncomputable def area : Charge N.P N.K := mulCharge len len

/-- The charge on `P` with the total `c`. -/
noncomputable def vec (c : 𝓕 → ℚ) : Charge N.P (𝓕 → ℚ) := (lineCharge N.π₁.toAddMonoidHom).prod (smulAddHom ℚ (𝓕 → ℚ)) (lineCharge (N.π₂ c).toAddMonoidHom)

/-- The rectangle of two intervals. -/
theorem area_rect {a b a' b' : N.K} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) (h0' : 0 ≤ a') (hab' : a' ≤ b') (h1' : b' ≤ 1) :
    N.area (iv a b h0 hab h1 ×ˢ iv a' b' h0' hab' h1') = (b - a) * (b' - a') := by
  rw [area, mulCharge_rect _ _ (isClopen_iv _ _ _), len_iv, len_iv]

theorem vec_rect (c : 𝓕 → ℚ) {a b a' b' : N.K} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) (h0' : 0 ≤ a') (hab' : a' ≤ b') (h1' : b' ≤ 1) :
    N.vec c (iv a b h0 hab h1 ×ˢ iv a' b' h0' hab' h1') = N.π₁ (b - a) • N.π₂ c (b' - a') := by
  rw [vec, Charge.prod_rect _ _ _ (isClopen_iv _ _ _), lineCharge_iv, lineCharge_iv]; rfl

theorem area_univ : N.area univ = 1 := by
  rw [← univ_prod_univ, area, mulCharge_rect _ _ isClopen_univ, len, lineCharge_univ]
  exact mul_one 1

theorem vec_univ (c : 𝓕 → ℚ) : N.vec c univ = c := by
  rw [← univ_prod_univ, vec, Charge.prod_rect _ _ _ isClopen_univ, lineCharge_univ, lineCharge_univ]
  change N.π₁ 1 • N.π₂ c 1 = c
  rw [π₁_one, π₂_one, one_smul]

/-- A nonempty clopen set contains a nondegenerate rectangle of intervals. -/
theorem exists_iv_rect {U : Set N.P} (hU : IsClopen U) (hne : U.Nonempty) : ∃ (a b a' b' : N.K) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1)
    (h0' : 0 ≤ a') (hab' : a' < b') (h1' : b' ≤ 1), iv a b h0 hab.le h1 ×ˢ iv a' b' h0' hab'.le h1' ⊆ U := by
  obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := exists_rect hU hne
  obtain ⟨a, b, h6, h7, h8, h9⟩ := exists_iv_subset h1 h3
  obtain ⟨a', b', h6', h7', h8', h9'⟩ := exists_iv_subset h2 h4
  exact ⟨a, b, a', b', h6, h7, h8, h6', h7', h8', (prod_mono h9 h9').trans h5⟩

/-- An element of the field that is small together with a rational multiple of `1/n²`. -/
theorem exists_index {s : N.K} (hs : 0 < s) (a : ℚ) : ∃ n : ℕ, (1 / ((n : N.K) + 1)) ≤ s ∧ ((a / ((n : ℚ) + 1) ^ 2 : ℚ) : N.K) ≤ s := by
  have hs' : (0 : ℝ) < s := hs
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / (s : ℝ)) (a / s))
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hn
  have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n, ?_, ?_⟩
  · have h4 : ((1 / ((n : N.K) + 1) : N.K) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    change ((1 / ((n : N.K) + 1) : N.K) : ℝ) ≤ s
    rw [h4, div_le_iff₀ h3]
    rw [div_lt_iff₀ hs'] at h1
    nlinarith
  · have h4 : (((a / ((n : ℚ) + 1) ^ 2 : ℚ) : N.K) : ℝ) = a / ((n : ℝ) + 1) ^ 2 := by
      change ((a / ((n : ℚ) + 1) ^ 2 : ℚ) : ℝ) = _
      push_cast; rfl
    change (((a / ((n : ℚ) + 1) ^ 2 : ℚ) : N.K) : ℝ) ≤ s
    rw [h4, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hs'] at h2
    have h5 : (a : ℝ) ≤ s * ((n : ℝ) + 1) := by nlinarith
    have h6 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (a : ℝ) ≤ s * ((n : ℝ) + 1) * 1 := by rw [mul_one]; exact h5
      _ ≤ s * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by gcongr
      _ = _ := by ring

/-- **The exchange of rectangles in the proof of Lemma 3.** A rectangle with sides `a/n²` and `t τ n` has the charge `a e_τ`. With the sides
exchanged it has the same area and the charge zero. -/
theorem exch_vec (c : 𝓕 → ℚ) (τ : 𝓕) {a : ℚ} (ha : 0 < a) : Exch (N.area.pair (N.vec c)) univ (Pi.single τ a) := fun R _ R' _ hc hc' hne hne' => by
  obtain ⟨x, x', y, y', hx0, hx, hx1, hy0, hy, hy1, hR⟩ := N.exists_iv_rect hc hne
  obtain ⟨z, z', w, w', hz0, hz, hz1, hw0, hw, hw1, hR'⟩ := N.exists_iv_rect hc' hne'
  have hs : 0 < min (min (x' - x) (y' - y)) (min (z' - z) (w' - w)) := by
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> exact sub_pos.2 ‹_›
  obtain ⟨n, h1, h2⟩ := N.exists_index hs a
  set r : ℚ := a / ((n : ℚ) + 1) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hrK : (0 : N.K) < (r : N.K) := by exact_mod_cast hr0
  set t := N.t τ n with htdef
  have ht0 : 0 < t := N.t_pos τ n
  have ht1 : t ≤ min (min (x' - x) (y' - y)) (min (z' - z) (w' - w)) := (N.t_lt τ n).le.trans h1
  obtain ⟨h3, h4⟩ := le_min_iff.1 ht1
  obtain ⟨h5, h6⟩ := le_min_iff.1 h2
  obtain ⟨tx, -⟩ := le_min_iff.1 h3
  obtain ⟨-, tw⟩ := le_min_iff.1 h4
  obtain ⟨-, ry⟩ := le_min_iff.1 h5
  obtain ⟨rz, -⟩ := le_min_iff.1 h6
  have e1 : x ≤ x + t := by linarith
  have e2 : x + t ≤ x' := by linarith
  have e3 : y ≤ y + r := by linarith
  have e4 : y + (r : N.K) ≤ y' := by linarith
  have e5 : z ≤ z + r := by linarith
  have e6 : z + (r : N.K) ≤ z' := by linarith
  have e7 : w ≤ w + t := by linarith
  have e8 : w + t ≤ w' := by linarith
  refine ⟨iv x (x + t) hx0 e1 (e2.trans hx1) ×ˢ iv y (y + r) hy0 e3 (e4.trans hy1), (prod_mono (iv_mono _ _ _ _ _ _ le_rfl e2)
    (iv_mono _ _ _ _ _ _ le_rfl e4)).trans hR, iv z (z + r) hz0 e5 (e6.trans hz1) ×ˢ iv w (w + t) hw0 e7 (e8.trans hw1),
    (prod_mono (iv_mono _ _ _ _ _ _ le_rfl e6) (iv_mono _ _ _ _ _ _ le_rfl e8)).trans hR',
    (isClopen_iv _ _ _).prod (isClopen_iv _ _ _), (isClopen_iv _ _ _).prod (isClopen_iv _ _ _), ?_, ?_⟩
  · change N.area _ = N.area _
    rw [area_rect, area_rect]; ring
  · change N.vec c _ = N.vec c _ + _
    rw [vec_rect, vec_rect]
    have f1 : z + (r : N.K) - z = r := by ring
    have f2 : w + t - w = t := by ring
    have f3 : x + t - x = t := by ring
    rw [f1, f2, f3, π₁_rat, htdef, π₁_t, π₂_t, zero_smul, zero_add, ← Pi.single_smul, smul_eq_mul]
    congr 1
    rw [hr]
    field_simp

/-- **Lemma 3, filling.** -/
theorem fillsOn (c : 𝓕 → ℚ) : FillsOn (N.area.pair (N.vec c)) univ := by
  have h1 : PosOn N.area univ := posOn_len.prod posOn_len
  have h2 : DivOn N.area univ := DivOn.prod posOn_len divOn_len
  refine FillsOn.of_generators h1 h2 (closure_single (ι := 𝓕)) ?_
  rintro w ⟨τ, a, ha, rfl⟩
  exact N.exch_vec c τ ha

/-! ### The homeomorphism -/

/-- The minimal homeomorphism of Lemma 3. -/
noncomputable def shift : N.P ≃ₜ N.P := (turn N.α₁).prodCongr (turn N.α₂)

theorem shift_apply (p : N.P) : N.shift p = (turn N.α₁ p.1, turn N.α₂ p.2) := rfl

theorem turn_zero {K : Subfield ℝ} (p : Line K) : turn (0 : K) p = p := Subtype.ext (funext fun U => congrArg p.1 (rotPre_zero _ U))

theorem turn_add {K : Subfield ℝ} (γ γ' : K) (p : Line K) : turn (γ + γ') p = turn γ' (turn γ p) := by
  refine Subtype.ext (funext fun U => ?_)
  rw [turn_apply, turn_apply, turn_apply]
  refine congrArg p.1 ?_
  rw [rotPre_comp]
  exact Subtype.ext (by simp only [rotPre, Subfield.coe_add, add_comm (γ : ℝ)])

theorem turn_neg {K : Subfield ℝ} (γ : K) (p : Line K) : turn (-γ) p = (turn γ).symm p := rfl

/-- The integral iterates. -/
theorem shift_zpow_mem {C : Set N.P} (h : ∀ x ∈ C, N.shift x ∈ C) (h' : ∀ x ∈ C, N.shift.symm x ∈ C) (m : ℤ) {p : N.P} (hp : p ∈ C) :
    ((turn ((m : N.K) * N.α₁) p.1, turn ((m : N.K) * N.α₂) p.2) : N.P) ∈ C := by
  induction m using Int.induction_on with
  | zero => simpa [turn_zero] using hp
  | succ n ih =>
    have h1 := h _ ih
    rw [shift_apply, ← turn_add, ← turn_add] at h1
    have e : ∀ α : N.K, (((n : ℤ) : N.K) * α + α) = (((n : ℤ) + 1 : ℤ) : N.K) * α := fun α => by push_cast; ring
    rwa [e, e] at h1
  | pred n ih =>
    have h1 := h' _ ih
    change ((turn N.α₁).symm _, (turn N.α₂).symm _) ∈ C at h1
    rw [← turn_neg, ← turn_neg, ← turn_add, ← turn_add] at h1
    have e : ∀ α : N.K, ((-(n : ℤ) : ℤ) : N.K) * α + -α = ((-(n : ℤ) - 1 : ℤ) : N.K) * α := fun α => by push_cast; ring
    rwa [e, e] at h1

theorem isCantor_P : IsCantor N.P := by
  have := N.countable
  exact (isCantor_line N.K).prod (isCantor_line N.K)

/-- **Lemma 3, minimality.** -/
theorem minimal {C : Set N.P} (hC : IsClosed C) (hne : C.Nonempty) (h : ∀ x ∈ C, N.shift x ∈ C) (h' : ∀ x ∈ C, N.shift.symm x ∈ C) : C = univ := by
  by_contra hcon
  obtain ⟨p, hp⟩ := hne
  -- a rectangle outside the closed set
  obtain ⟨q, hq⟩ := nonempty_compl.2 hcon
  obtain ⟨V, hV, hqV, hVC⟩ := N.isCantor_P.clopenBasis.mem_nhds_iff.1 (hC.isOpen_compl.mem_nhds hq)
  obtain ⟨a, b, a', b', h0, hab, h1, h0', hab', h1', hR⟩ := N.exists_iv_rect hV ⟨q, hqV⟩
  -- finitely many translates of the rectangle cover the points of `[0, 1)²`, which are dense
  obtain ⟨s, hs⟩ := exists_rot_cover N.indep h0 hab h1 h0' hab' h1'
  let D : Set N.P := ⋃ m ∈ s, (fun p : N.P => ((turn ((m : N.K) * N.α₁) p.1, turn ((m : N.K) * N.α₂) p.2) : N.P)) ⁻¹'
    (iv a b h0 hab.le h1 ×ˢ iv a' b' h0' hab'.le h1')
  have hD : IsClopen D := isClopen_biUnion_finset fun m _ => ((isClopen_iv _ _ _).prod (isClopen_iv _ _ _)).preimage
    (((turn _).continuous.comp continuous_fst).prodMk ((turn _).continuous.comp continuous_snd))
  have hDu : D = univ := by
    by_contra h2
    obtain ⟨P, Q, h3, h4, h5, h6, h7⟩ := exists_rect hD.compl (nonempty_compl.2 h2)
    obtain ⟨x, hx, hxP⟩ := exists_ev_mem h3.2 h5
    obtain ⟨y, hy, hyQ⟩ := exists_ev_mem h4.2 h6
    refine h7 (mk_mem_prod hxP hyQ) ?_
    obtain ⟨m, hm, h8, h9⟩ := hs x y
    refine mem_iUnion₂.2 ⟨m, hm, ?_, ?_⟩
    · change turn _ (ev _ x hx) ∈ _
      rw [turn_ev]
      refine (ev_mem_hat _ (ivAlg a b _ _ _)).2 ?_
      rw [Subfield.coe_mul]; exact h8
    · change turn _ (ev _ y hy) ∈ _
      rw [turn_ev]
      refine (ev_mem_hat _ (ivAlg a' b' _ _ _)).2 ?_
      rw [Subfield.coe_mul]; exact h9
  obtain ⟨m, -, hm⟩ := mem_iUnion₂.1 (hDu ▸ mem_univ p : p ∈ D)
  exact hVC (hR hm) (N.shift_zpow_mem h h' m hp)

/-- The homeomorphism preserves products of the charges of intervals. -/
theorem prod_shift {A B G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] (β : A →+ B →+ G) (π : N.K →+ A) (π' : N.K →+ B)
    {U : Set N.P} (hU : IsClopen U) : (lineCharge π).prod β (lineCharge π') (N.shift ⁻¹' U) = (lineCharge π).prod β (lineCharge π') U := by
  refine Charge.ext_rect (μ := ((lineCharge π).prod β (lineCharge π')).push N.shift.continuous) (fun P Q hP hQ => ?_) hU
  have h1 : N.shift ⁻¹' (P ×ˢ Q) = (turn N.α₁ ⁻¹' P) ×ˢ (turn N.α₂ ⁻¹' Q) := rfl
  rw [Charge.push_apply, h1, Charge.prod_rect _ _ _ (hP.preimage (turn N.α₁).continuous), Charge.prod_rect _ _ _ hP, lineCharge_turn π _ hP,
    lineCharge_turn π' _ hQ]

end Numbers

/-- The objects of Lemma 3: a countable subfield `K` of the reals, a Cantor space `P` with a minimal homeomorphism `Λ`, a probability `ν` on the
clopen sets with values in `K`, and for every `c` a charge `μ c` with the total `c`. The text uses `μ 0` and `μ (-d 1)`. -/
structure Base (𝓕 : Type) where
  K : Subfield ℝ
  countable : Countable K
  P : Type
  [top : TopologicalSpace P]
  cantor : IsCantor P
  Λ : P ≃ₜ P
  minimal : ∀ C : Set P, IsClosed C → C.Nonempty → (∀ x ∈ C, Λ x ∈ C) → (∀ x ∈ C, Λ.symm x ∈ C) → C = univ
  ν : Charge P K
  μ : (𝓕 → ℚ) → Charge P (𝓕 → ℚ)
  ν_univ : ν univ = 1
  μ_univ : ∀ c, μ c univ = c
  ν_inv : ∀ U, IsClopen U → ν (Λ ⁻¹' U) = ν U
  μ_inv : ∀ c U, IsClopen U → μ c (Λ ⁻¹' U) = μ c U
  fills : ∀ c, FillsOn (ν.pair (μ c)) univ

attribute [instance] Base.top

omit [DecidableEq 𝓕] in
/-- **Lemma 3.** The objects exist for every finite index set `𝓕`. -/
theorem lemma3 : Nonempty (Base 𝓕) := by
  classical
  obtain ⟨N⟩ := exists_numbers 𝓕
  exact ⟨{ K := N.K, countable := N.countable, P := N.P, cantor := N.isCantor_P, Λ := N.shift, minimal := fun C => N.minimal, ν := N.area, μ := N.vec
           ν_univ := N.area_univ, μ_univ := N.vec_univ, ν_inv := fun U hU => N.prod_shift _ _ _ hU, μ_inv := fun c U hU => N.prod_shift _ _ _ hU
           fills := N.fillsOn }⟩

namespace Base

variable {𝓕 : Type} (B : Base 𝓕)

instance : Countable B.K := B.countable
instance : CompactSpace B.P := B.cantor.compact
instance : T2Space B.P := B.cantor.t2
instance : SecondCountableTopology B.P := B.cantor.secondCountable
instance : TotallyDisconnectedSpace B.P := B.cantor.totallyDisconnected
instance : Nonempty B.P := B.cantor.nonempty

/-- The homeomorphism has no periodic points. -/
theorem no_periodic {x : B.P} {n : ℕ} (hn : 0 < n) : B.Λ^[n] x ≠ x := no_periodic_point B.cantor.noIsolated B.Λ B.minimal hn

end Base

end Paper11
