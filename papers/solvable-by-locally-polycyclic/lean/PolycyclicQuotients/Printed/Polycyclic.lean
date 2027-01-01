import PolycyclicQuotients.Printed.Charts

/-! # Section 5: charts for polycyclic groups

The group of the kernel in Section 5.1 is `π.ker`. A rule of Section 5.3 is a term of `Rule`, which
speaks about points. `rule_iff` is the definition with names. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open MetabelianHyperfinite Factors
open SolvableHyperfinite.Charts (Name Valid Kernel band Span)
open scoped Classical Pointwise

/-- **Theorem 12.** The chart serves all subgroups `K` of `Q`, that is, all pairs `(K,K)`. -/
theorem theorem12 {Q : Type} [Group Q] [Countable Q] (H : Subgroup Q)
    (h : VirtuallyPolycyclic H) : ∃ k, ∀ P : Finset Q, (∀ g ∈ P, g ∈ H) → ∃ R T : Finset Q,
      IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) (Set.diagonal (Subgroup Q)) T :=
  charts H h

/-! ### Section 5.1 -/

section Passage
variable {Δ Q : Type} [Group Δ] [Group Q]

/-- The set `Σ_m` of all products `a*f` with `a ∈ A_m` and `|f| ≤ m`. -/
def SigmaM (A : Subgroup Δ) (L : ProperIntegerLength Δ) (m : ℕ) : Set Δ :=
  {g | ∃ a ∈ band A L m, ∃ f, L.len f ≤ m ∧ a*f = g}

/-- The inclusion `Σ_m Σ_m' ⊆ Σ_(m'+2m)`. -/
theorem sigma_mul (A : Subgroup Δ) [A.Normal] (L : ProperIntegerLength Δ) (m m' : ℕ) :
    SigmaM A L m * SigmaM A L m' ⊆ SigmaM A L (m'+2*m) := by
  rintro _ ⟨g,hg,h,hh,rfl⟩
  exact Span.mul hg hh

/-- A set that is bounded over `A`. -/
def BoundedOver (A : Subgroup Δ) (L : ProperIntegerLength Δ) (S : Set Δ) : Prop :=
  ∃ m, S ⊆ SigmaM A L m

/-- Finite sets are bounded over `A`, and so are subsets, unions and products of such sets. Their
images in `Q` are finite. -/
theorem bounded_over (π : Δ →* Q) (L : ProperIntegerLength Δ) :
    (∀ S : Set Δ, S.Finite → BoundedOver π.ker L S) ∧
    (∀ S S' : Set Δ, S ⊆ S' → BoundedOver π.ker L S' → BoundedOver π.ker L S) ∧
    (∀ S S' : Set Δ, BoundedOver π.ker L S → BoundedOver π.ker L S' →
      BoundedOver π.ker L (S ∪ S') ∧ BoundedOver π.ker L (S * S')) ∧
    ∀ S : Set Δ, BoundedOver π.ker L S → (π '' S).Finite := by
  let B := SolvableHyperfinite.Charts.scale (MonoidHom.id Δ) π.ker L
  exact ⟨fun _ h => B.finite h,fun _ _ h => B.sub h,fun _ _ h k => ⟨B.union h k,B.mul h k⟩,
    fun S h => SolvableHyperfinite.Charts.Span.finite_image (φ := MonoidHom.id Δ) h⟩

/-- **Lemma 13.** The new type is `none`, and the type `i` becomes `some i`. The new chart serves
the pairs `p = (L,K)` in statement 3. -/
theorem lemma13 [Countable Δ] [Countable Q] (π : Δ →* Q) (sur : Function.Surjective π)
    (tract : Tractable π.ker) (L : ProperIntegerLength Δ) {I : Type} [Finite I] {c : I → ℕ}
    {P R : I → Finset Q} {M : Set (Subgroup Q × Subgroup Q)} {T : Finset Q}
    (chart : IsChart ⊤ c P R M T) :
    ∃ C : Finset Q, ∀ m : ℕ, ∃ D ≤ π.ker, Group.FG D ∧ ∃ b : ℕ, ∀ P' : Option I → Finset Δ,
      (∀ i, ∀ g ∈ P' (some i), g ∈ SigmaM π.ker L m ∧ π g ∈ P i) →
      ∃ (R' : Option I → Finset Δ) (T' : Finset Δ),
        IsChart ⊤ (fun i : Option I => i.elim (Kernel.size π.ker D) c) P' R'
          {p | (p.2.map π,p.2.map π) ∈ M ∧ ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ p.2.map π →
            ∃ h ∈ p.1, π h = v⁻¹*w ∧ L.len h ≤ m} T' ∧
        ∀ i, (∀ g ∈ R' (some i), π g ∈ R i) ∧
          ∀ g ∈ (R' (some i))⁻¹ * R' (some i), g ∈ SigmaM π.ker L b := by
  obtain ⟨C,hC⟩ := passage sur ((tractable_iff π.ker).mp tract) L chart
  refine ⟨C,fun m => ?_⟩
  obtain ⟨D,le,fg,b,h⟩ := hC m
  exact ⟨D,le,fg,b,h⟩

end Passage

/-! ### Section 5.2 -/

/-- **Proposition 14.** -/
theorem proposition14 {H : Type} [Group H] [Countable H] (n : ℕ) (M : ℕ → Subgroup H)
    [∀ i, (M i).Normal] [Finite (H ⧸ M 0)] (bot : M n = ⊥) (down : ∀ i, M (i+1) ≤ M i) (d : ℕ → ℕ)
    (fac : ∀ i < n, (∀ a b : Factor (M (i+1)) (M i), a*b = b*a) ∧
      RationalRank (Factor (M (i+1)) (M i)) (d i)) (K : Subgroup H) (P : Finset H) :
    ∃ R T : Finset H, IsChart ⊤ (fun _ : Unit => 1+∑ i ∈ Finset.range n, (d i+1)*2^d i)
      (fun _ => P) (fun _ => R) {(K,K)} T :=
  one_subgroup n M bot down d (fun i hi => ⟨(comm_iff _ _).mp (fac i hi).1,
    (rankLE_iff _ _ _).mpr fun _ he => (fac i hi).2.2 he⟩) K P fun _ _ => Subgroup.mem_top _

/-- The remark after Proposition 14: charts for a subgroup of finite Hirsch length. They serve the
subgroups `K` with `K ∩ H = 1`, that is, the pairs `(K,K)` for these `K`. -/
theorem free_remark {Q : Type} [Group Q] [Countable Q] (H : Subgroup Q) (h : FiniteHirsch H) :
    ∃ k, ∀ P : Finset Q, (∀ g ∈ P, g ∈ H) → ∃ R T : Finset Q,
      IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) {p | p.1 = p.2 ∧ p.2 ⊓ H = ⊥} T :=
  free_charts H h

/-! ### Section 5.3 -/

section Rules
variable {H : Type} [Group H]

/-- The definition of a rule with the moves `P`, the representatives `R` and the tests `T` that
covers the subgroups in `N`. `Rule` is defined by (10) for all actions and all colorings that detect
`T`. By the remarks on names of points this is the statement below for all subgroups `K` and all
names that are valid for `K` and `T`. -/
theorem rule_iff (k : ℕ) (P R T : Finset H) (N : Set (Subgroup H)) : Rule k P R T N ↔
    1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ ∀ q, T.card < q → ∃ (D : Fin k → Set (Name H q))
      (r : Fin k → Name H q → H), (∀ j, ∀ z ∈ D j, r j z ∈ R) ∧
      (∃ W : Finset H, ∀ y z : Name H q, (∀ w ∈ W, y w = z w) →
        ∀ j, (y ∈ D j ↔ z ∈ D j) ∧ (y ∈ D j → r j y = r j z)) ∧
      ∀ (K : Subgroup H) (z : Name H q), Valid K K T z → (K ∈ N → ∃ j, z ∈ D j) ∧
        ∀ j, ∀ g ∈ P, z ∈ D j → g • z ∈ D j → (r j z)⁻¹ * r j (g • z) * g ∈ K := by
  constructor
  · intro h
    refine ⟨h.one,h.symm,fun q hq => ?_⟩
    obtain ⟨D,r,W,mem,win,act⟩ := h.rule q hq
    refine ⟨D,r,mem,⟨W,win⟩,fun K z hz => ?_⟩
    obtain ⟨st,f,det,nz⟩ := names_from_cosets K T z hz
    obtain ⟨cov,ok⟩ := act _ f det
    refine ⟨fun hK => ?_,fun j g hg u v => ?_⟩
    · obtain ⟨j,hj⟩ := cov ((1 : H) : H ⧸ K) (by rw [st]; exact hK)
      exact ⟨j,nz ▸ hj⟩
    · have e := ok j g hg ((1 : H) : H ⧸ K) (by rw [nz]; exact u)
        (by rw [← PolycyclicQuotients.name_smul,nz]; exact v)
      rw [← PolycyclicQuotients.name_smul,nz] at e
      have e : ((r j z*1 : H) : H ⧸ K) = ((r j (g • z)*(g*1) : H) : H ⧸ K) := e
      simpa only [mul_one,mul_assoc] using QuotientGroup.eq.mp e
  · rintro ⟨one,symm,h⟩
    refine ⟨one,symm,fun q hq => ?_⟩
    obtain ⟨D,r,mem,⟨W,win⟩,ok⟩ := h q hq
    refine ⟨D,r,W,mem,win,fun X _ f det => ⟨fun x hx => (ok _ _ (valid_name det x)).1 hx,
      fun j g hg x u v => ?_⟩⟩
    rw [← PolycyclicQuotients.name_smul] at v ⊢
    have m := (ok _ _ (valid_name det x)).2 j g hg u v
    have m : ((r j (name f x))⁻¹ * r j (g • name f x) * g) • x = x := m
    have e := congrArg (fun y => r j (name f x) • y) m
    simp only [smul_smul,mul_assoc,mul_inv_cancel_left] at e
    rw [smul_smul]
    exact e.symm

/-- **Lemma 15.** -/
theorem lemma15 [Countable H] {k : ℕ} {P R T : Finset H} {M : Set (Subgroup H × Subgroup H)}
    (h : IsChart ⊤ (fun _ : Unit => k) (fun _ => P) (fun _ => R) M T) (K : Subgroup H)
    (hK : (K,K) ∈ M) : ∃ F T' : Finset H, Rule k P R T' {K' | ∀ g ∈ F, g ∈ K' ↔ g ∈ K} :=
  near (h.sub (Set.singleton_subset_iff.mpr hK))

/-- **Lemma 16.** -/
theorem lemma16 {k : ℕ} {P R₁ T₁ R₂ T₂ : Finset H} {N₁ N₂ : Set (Subgroup H)}
    (symm : ∀ g ∈ P, g⁻¹ ∈ P) (h₁ : Rule k P R₁ T₁ N₁)
    (h₂ : Rule k (P ∪ P*R₁⁻¹*R₁*P) R₂ T₂ N₂) : ∃ R T : Finset H, Rule k P R T (N₁ ∪ N₂) :=
  merge symm h₁ h₂

end Rules

end PolycyclicQuotients.Printed
