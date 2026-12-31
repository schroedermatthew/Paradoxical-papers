import Paper11.DCount
import Paper11.LemmaFour
import Paper11.LemmaThree

/-!
# Paper 11, Lemma 6, part 3 (Section 5): two sections of equal mass and different charge

Let `Q` be a space with a positive rational charge `νQ` and a charge `lam` with values in the group of charges. The space `S` is the product of `D`, `P`
and `Q`. In Lean the factors are ordered as `(D × Q) × P`. The map `T₂` advances the position in `D`, acts by `Λ` on `P` and fixes `Q`. The charge of a
clopen set is the sum of a product term and the term `asym`, which compares the points of the first line with the point at infinity.

The sections over `A₀` and `A₁` have the same mass, and their charges are the total of `lam` and zero.
-/

namespace Paper11

open Set Function Filter Topology

variable {𝓕 : Type} (B : Base 𝓕) (w : Weights) {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] (νQ : Charge Q ℚ) (lam : Charge Q (𝓕 → ℚ))
  (p₀ : B.P)

/-- The space `S` of Lemma 6. -/
abbrev SSpace (B : Base 𝓕) (Q : Type*) := (D × Q) × B.P

namespace SSpace

/-- The map `T₂`. -/
noncomputable def step (B : Base 𝓕) (Q : Type*) [TopologicalSpace Q] : SSpace B Q ≃ₜ SSpace B Q :=
  ((D.shift 1).prodCongr (Homeomorph.refl Q)).prodCongr B.Λ

theorem step_apply (u : D) (y : Q) (p : B.P) : step B Q ((u, y), p) = ((D.adv 1 u, y), B.Λ p) := rfl

/-- The product of the measures of `D` and `Q`. -/
noncomputable def base : Charge (D × Q) ℚ := mulCharge w.ν νQ

/-- The mass of the space `S`. -/
noncomputable def mass : Charge (SSpace B Q) B.K := massProd (base w νQ) B.ν

/-- The product term of the charge. -/
noncomputable def product : Charge (SSpace B Q) (𝓕 → ℚ) := chargeProd (base w νQ) (B.μ 0)

variable {B}

/-- The set `U_{u,k}` of the text. -/
def section' (u : D) (k : ℤ) (U : Set (SSpace B Q)) : Set Q := {y | ((u, y), (B.Λ ^ k) p₀) ∈ U}

omit [CompactSpace Q] in
theorem isClopen_section' (u : D) (k : ℤ) {U : Set (SSpace B Q)} (hU : IsClopen U) : IsClopen (section' p₀ u k U) :=
  hU.preimage ((Continuous.prodMk_right u).prodMk continuous_const)

/-- One term of the charge `asym`. -/
noncomputable def term (k : ℤ) (U : Set (SSpace B Q)) : 𝓕 → ℚ :=
  lam (section' p₀ (D.line false k) k U) - lam (section' p₀ D.inf k U)

/-- For a clopen set only finitely many terms are different from zero. -/
theorem finite_term {U : Set (SSpace B Q)} (hU : IsClopen U) : (support fun k => term lam p₀ k U).Finite := by
  -- the section over a point of `D` is a locally constant function of the point
  let f : D × (Q × B.P) → SSpace B Q := fun z => ((z.1, z.2.1), z.2.2)
  have hf : Continuous f := by fun_prop
  have h1 := locallyConstant_section (hU.preimage hf)
  have h2 := (D.tendsto_line false).eventually ((IsLocallyConstant.iff_eventually_eq _).1 h1 D.inf)
  refine h2.subset fun k hk h3 => hk ?_
  have h4 : section' p₀ (D.line false k) k U = section' p₀ D.inf k U := by
    ext y
    have h5 := Set.ext_iff.1 h3 (y, (B.Λ ^ k) p₀)
    exact h5
  change term lam p₀ k U = 0
  rw [term, h4, sub_self]

/-- **The charge `μ_as` of Lemma 6.** -/
noncomputable def asym : Charge (SSpace B Q) (𝓕 → ℚ) where
  toFun U := ∑ᶠ k, term lam p₀ k U
  union' U V hU hV hd := by
    rw [← finsum_add_distrib (finite_term lam p₀ hU) (finite_term lam p₀ hV)]
    refine finsum_congr fun k => ?_
    have h1 : ∀ u, lam (section' p₀ u k (U ∪ V)) = lam (section' p₀ u k U) + lam (section' p₀ u k V) := fun u =>
      lam.union (isClopen_section' p₀ u k hU) (isClopen_section' p₀ u k hV) (disjoint_left.2 fun y hy hy' => disjoint_left.1 hd hy hy')
    rw [term, term, term, h1, h1]
    abel

theorem asym_apply (U : Set (SSpace B Q)) : asym lam p₀ U = ∑ᶠ k, term lam p₀ k U := rfl

/-- The charge `μ_S` of Lemma 6. -/
noncomputable def charge : Charge (SSpace B Q) (𝓕 → ℚ) := asym lam p₀ + product B w νQ

/-! ### Invariance -/

omit [CompactSpace Q] in
theorem section'_step (u : D) (k : ℤ) (U : Set (SSpace B Q)) : section' p₀ u k (step B Q ⁻¹' U) = section' p₀ (D.adv 1 u) (k + 1) U := by
  ext y
  change ((D.adv 1 u, y), B.Λ ((B.Λ ^ k) p₀)) ∈ U ↔ ((D.adv 1 u, y), (B.Λ ^ (k + 1)) p₀) ∈ U
  have h : (B.Λ ^ (k + 1)) p₀ = B.Λ ((B.Λ ^ k) p₀) := by rw [add_comm, zpow_one_add]; rfl
  rw [h]

/-- **Lemma 6, part 3.** The charge `μ_as` is invariant under `T₂`. -/
theorem asym_step (U : Set (SSpace B Q)) : asym lam p₀ (step B Q ⁻¹' U) = asym lam p₀ U := by
  rw [asym_apply, asym_apply, ← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k => term lam p₀ k U)]
  exact finsum_congr fun k => by rw [term, section'_step, section'_step]; rfl

theorem base_step {U : Set (D × Q)} (hU : IsClopen U) : base w νQ (Prod.map (D.shift 1) id ⁻¹' U) = base w νQ U :=
  Charge.prod_preimage _ (D.shift 1).continuous continuous_id (fun _ hP => w.ν_shift 1 hP) (fun _ _ => rfl) hU

/-- **Lemma 6, part 3.** The mass is invariant under `T₂`. -/
theorem mass_step {U : Set (SSpace B Q)} (hU : IsClopen U) : mass B w νQ (step B Q ⁻¹' U) = mass B w νQ U :=
  Charge.prod_preimage _ ((D.shift 1).continuous.prodMap continuous_id) B.Λ.continuous
    (fun _ hP => congrArg (algebraMap ℚ B.K) (base_step w νQ hP)) (fun P hP => B.ν_inv P hP) hU

theorem product_step {U : Set (SSpace B Q)} (hU : IsClopen U) : product B w νQ (step B Q ⁻¹' U) = product B w νQ U :=
  Charge.prod_preimage _ ((D.shift 1).continuous.prodMap continuous_id) B.Λ.continuous (fun _ hP => base_step w νQ hP) (fun P hP => B.μ_inv 0 P hP) hU

/-- **Lemma 6, part 3.** The charge is invariant under `T₂`. -/
theorem charge_step {U : Set (SSpace B Q)} (hU : IsClopen U) : charge w νQ lam p₀ (step B Q ⁻¹' U) = charge w νQ lam p₀ U := by
  rw [charge, Charge.add_apply, Charge.add_apply, asym_step, product_step w νQ hU]

/-- **Lemma 6, part 3.** The map `T₂` has no periodic point. -/
theorem no_periodic (x : SSpace B Q) {n : ℕ} (hn : 0 < n) : (step B Q)^[n] x ≠ x := fun h => by
  have h1 : ∀ n, ((step B Q)^[n] x).2 = B.Λ^[n] x.2 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  exact B.no_periodic hn ((h1 n).symm.trans (congrArg Prod.snd h))

/-! ### The three sections -/

/-- The points over `A_e` with the coordinate in `Q` in the set `V`. -/
def part (B : Base 𝓕) (e : Fin 3) (V : Set Q) : Set (SSpace B Q) := (D.A e ×ˢ V) ×ˢ univ

/-- The part of the space over `A_e`. -/
def over (B : Base 𝓕) (Q : Type*) (e : Fin 3) : Set (SSpace B Q) := part B e univ

omit [CompactSpace Q] in
theorem isClopen_part (e : Fin 3) {V : Set Q} (hV : IsClopen V) : IsClopen (part B e V) := ((D.isClopen_A e).prod hV).prod isClopen_univ

omit [CompactSpace Q] in
theorem isClopen_over (e : Fin 3) : IsClopen (over B Q e) := isClopen_part e isClopen_univ

omit [CompactSpace Q] [TopologicalSpace Q] in
theorem mem_part {e : Fin 3} {V : Set Q} {x : SSpace B Q} : x ∈ part B e V ↔ x.1.1 ∈ D.A e ∧ x.1.2 ∈ V := by simp [part]

omit [CompactSpace Q] [TopologicalSpace Q] in
theorem mem_over {e : Fin 3} {x : SSpace B Q} : x ∈ over B Q e ↔ x.1.1 ∈ D.A e := by simp [over, mem_part]

theorem product_part (e : Fin 3) {V : Set Q} (hV : IsClopen V) : product B w νQ (part B e V) = 0 := by
  rw [product, part, chargeProd_rect _ _ ((D.isClopen_A e).prod hV), B.μ_univ, smul_zero]

/-- **Lemma 6, part 3.** The mass of the part over `A_e`. -/
theorem mass_part (e : Fin 3) {V : Set Q} (hV : IsClopen V) : mass B w νQ (part B e V) = algebraMap ℚ B.K (w.ν (D.A e) * νQ V) := by
  rw [mass, part, massProd_rect _ _ ((D.isClopen_A e).prod hV), B.ν_univ, mul_one, base, mulCharge_rect _ _ (D.isClopen_A e)]

omit [CompactSpace Q] [TopologicalSpace Q] in
theorem section'_part (e : Fin 3) (V : Set Q) (u : D) (k : ℤ) [Decidable (u ∈ D.A e)] :
    section' p₀ u k (part B e V) = if u ∈ D.A e then V else ∅ := by
  ext y
  change _ ∈ part B e V ↔ _
  rw [mem_part]
  by_cases h : u ∈ D.A e <;> simp [h]

theorem line_mem_A_zero {k : ℤ} : D.line false k ∈ D.A 0 ↔ k = 0 := by
  rw [D.mem_A_zero]
  constructor
  · rintro (h | ⟨n, h⟩)
    · exact (D.line.inj h).2
    · exact D.noConfusion h
  · rintro rfl; exact Or.inl rfl

/-- **Lemma 6, part 3.** The value of `μ_as` on the part over `A₀`. -/
theorem asym_part_zero (V : Set Q) : asym lam p₀ (part B 0 V) = lam V := by
  classical
  rw [asym_apply, finsum_eq_single _ (0 : ℤ)]
  · rw [term, section'_part, section'_part, ite_eq_left (line_mem_A_zero.2 rfl), ite_eq_right (by change ¬((2 : Fin 3) = 0); decide), lam.empty, sub_zero]
  · intro k hk
    rw [term, section'_part, section'_part, ite_eq_right fun h => hk (line_mem_A_zero.1 h), ite_eq_right (by change ¬((2 : Fin 3) = 0); decide), sub_self]

/-- **Lemma 6, part 3.** The value of `μ_as` on the part over `A₁`. -/
theorem asym_part_one (V : Set Q) : asym lam p₀ (part B 1 V) = 0 := by
  classical
  rw [asym_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have h1 : D.line false k ∉ D.A 1 := fun h => by
    rcases D.mem_A_one.1 h with h | ⟨n, h⟩
    · exact absurd (D.line.inj h).1 (by decide)
    · exact D.noConfusion h
  rw [term, section'_part, section'_part, ite_eq_right h1, ite_eq_right (by change ¬((2 : Fin 3) = 1); decide), sub_self]

/-- **Lemma 6, part 3.** The value of `μ_as` on the part over `A₂`. -/
theorem asym_part_two (V : Set Q) : asym lam p₀ (part B 2 V) = -lam V := by
  classical
  have h2 : ∀ k : ℤ, D.line false k ∈ D.A 2 ↔ k ≠ 0 := fun k => by
    change (if k = 0 then (if false then (1 : Fin 3) else 0) else 2) = 2 ↔ _
    by_cases h : k = 0 <;> simp [h]
  have h3 : D.inf ∈ D.A 2 := rfl
  rw [asym_apply, finsum_eq_single _ (0 : ℤ)]
  · rw [term, section'_part, section'_part, ite_eq_right fun h => (h2 0).1 h rfl, ite_eq_left h3, lam.empty, zero_sub]
  · intro k hk
    rw [term, section'_part, section'_part, ite_eq_left ((h2 k).2 hk), ite_eq_left h3, sub_self]

/-- **Lemma 6, part 3.** The charge of the part over `A_e`: there are the values `λ_Q`, `0` and `-λ_Q` for `e = 0, 1, 2`. -/
theorem charge_part (e : Fin 3) {V : Set Q} (hV : IsClopen V) :
    charge w νQ lam p₀ (part B e V) = if e = 0 then lam V else if e = 1 then 0 else -lam V := by
  rw [charge, Charge.add_apply, product_part _ _ _ hV, add_zero]
  match e with
  | 0 => exact asym_part_zero _ _ _
  | 1 => exact asym_part_one _ _ _
  | 2 => exact asym_part_two _ _ _

/-- **Lemma 6, part 3.** The pair is filling. -/
theorem fillsOn (hQ : PosOn νQ univ) : FillsOn ((mass B w νQ).pair (charge w νQ lam p₀)) univ := by
  have hb : PosOn ((base w νQ).map (algebraMap ℚ B.K).toAddMonoidHom) univ := fun U hU hUc hne => by
    have h1 : 0 < base w νQ U := w.posOn_ν.prod hQ U hU hUc hne
    change (0 : B.K) < algebraMap ℚ B.K (base w νQ U)
    rw [eq_ratCast]
    exact_mod_cast h1
  have h1 := lemma4 hb (B.fills 0) (one_ne_zero (α := ℚ)) (κ := asym lam p₀) fun U hU hne => by
    -- a rectangle over an isolated point of `D`
    obtain ⟨W, V, hW, hV, hWne, hVne, hWV⟩ := exists_rect hU hne
    obtain ⟨W₁, W₂, hW₁, hW₂, hW₁ne, hW₂ne, hW'⟩ := exists_rect hW hWne
    obtain ⟨n, j, hj⟩ := D.exists_cyc_mem hW₁.2 hW₁ne
    refine ⟨{D.cyc n j} ×ˢ W₂, V, IsClopen.prod ⟨isClosed_singleton, D.isOpen_cyc n j⟩ hW₂, hV, (singleton_nonempty _).prod hW₂ne, hVne,
      (prod_mono ((prod_mono (singleton_subset_iff.2 hj) subset_rfl).trans hW') subset_rfl).trans hWV, fun R hR _ => ?_⟩
    rw [asym_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    have h2 : ∀ u, u ≠ D.cyc n j → section' p₀ u k R = ∅ := fun u hu => eq_empty_of_forall_notMem fun y hy => hu (hR hy).1.1
    rw [term, h2 _ (fun h => D.noConfusion h), h2 _ (fun h => D.noConfusion h), sub_self]
  refine h1.congr fun U _ _ => ?_
  have h2 : (base w νQ).map (AddMonoidHom.mulLeft (1 : ℚ)) = base w νQ := by
    cases base w νQ
    simp only [Charge.map, AddMonoidHom.coe_mulLeft, one_mul]
  rw [h2]
  rfl

end SSpace

end Paper11
