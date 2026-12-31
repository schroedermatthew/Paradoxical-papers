import Paper6.LiftActualRoot

/-! # Supplementary checks for the coefficient argument (§10.3)

The exceptional set is clopen in the ambient space. On the actual
finite stage the coefficients determined on active roots are unique. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board Paper6.Ray Filter Topology

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h N k : ℕ}

theorem clopen_failure [NeZero k] (φ : FreeGroup (Fin m) →* Γ) (I : C(B,ℤ))
    (A : ZMod k → C(B,ℤ)) (h : ℕ) : IsClopen {x | ¬ Many φ I A h x} := by
  suffices lc : IsLocallyConstant (Many φ I A h) by simpa using lc.isClopen_fiber False
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have loc (f : C(B,ℤ)) := ((IsLocallyConstant.iff_continuous _).mpr f.continuous).eventually_eq x
  have st : ∀ᶠ y in 𝓝 x, ∀ i j, Step φ I A y i j ↔ Step φ I A x i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    let g := (φ (FreeGroup.of j))⁻¹
    filter_upwards [loc (Paper5.pull g I),loc (Paper5.pull g (A (i+1))),loc (A i)]
      with y hy he ha
    simp only [Paper5.pull_apply,g] at hy he
    simp only [Step,hy,he,ha]
  filter_upwards [loc I,st] with y he hs
  simp only [Many,he,hs]

variable (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B}
  (u : Chosen (setupII A d q D big room) J E w t N)
  (hist : (setupII A d q D big room).History J E w t N)

include hist in
theorem coefficient_unique [Nonempty B] (k : ℕ) (c : ZMod (k+1) → C(B,ℤ))
    {a b : ℤ} (ha : ∀ x, x ∉ u.region k → ∀ i, c i x = a)
    (hb : ∀ x, x ∉ u.region k → ∀ i, c i x = b) : a = b := by
  obtain ⟨x,hx⟩ := active_root A d q D u hist
  exact (ha x (hx k) 0).symm.trans (hb x (hx k) 0)

end Paper6.Lift
