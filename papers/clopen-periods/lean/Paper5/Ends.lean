import Paper5.Mixing

/-!
# Choosing ends (§§5.2–5.3 and 7.5)

Separate the contribution of the vertex equations from the descent to
the base (Lemma 7). The proof of the divisibility step uses mixing
of the particular torsion factor and projects out the integer charge.
-/

noncomputable section

namespace Paper5.Forest
open Filter Classical
variable {Γ X Y L : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Γ X] [MulAction Γ Y] [CompactSpace X] [CompactSpace Y] [Fintype L]

/-- If the function at a vertex agrees with the functions at the
other vertices in its infinite component, it cannot see the extra factor. -/
theorem independent (hm : Mixing Γ Y) (a : L → C(X × Y, ℤ)) (x : X) (l : L)
    (T : Set (Γ × L)) (hi : T.Infinite)
    (he : ∀ v ∈ T, ∀ y : Y, a l (x,y) = a v.2 (v.1⁻¹ • x, v.1⁻¹ • y)) (y z : Y) :
    a l (x,y) = a l (x,z) := by
  let A (j : L) (w : X) (u : Y) := a j (w,u)
  have lc (j : L) := locallyConstant_slices (ClopenCharge.asLocal (a j)).isLocallyConstant
  have hs : (⋃ j, Set.range (A j)).Finite :=
    Set.finite_iUnion fun j => (lc j).range_finite
  have ev (y : Y) : ∀ᶠ g : Γ in cofinite, ∀ j w,
      ∃ u, a l (x,u) = a l (x,y) ∧ A j w (g • u) = A j w z := by
    have aux : ∀ᶠ g : Γ in cofinite, ∀ b ∈ ⋃ j, Set.range (A j),
        ∃ u, a l (x,u) = a l (x,y) ∧ b (g • u) = b z := by
      refine (eventually_all_finite hs).mpr ?_
      intro b hb
      obtain ⟨j,w,rfl⟩ := Set.mem_iUnion.mp hb
      exact hm {u | a l (x,u) = a l (x,y)} {u | a j (w,u) = a j (w,z)}
        (isOpen_discrete {a l (x,y)} |>.preimage
          ((a l).continuous.comp (continuous_const.prodMk continuous_id)))
        (isOpen_discrete {a j (w,z)} |>.preimage
          ((a j).continuous.comp (continuous_const.prodMk continuous_id))) ⟨y,rfl⟩ ⟨z,rfl⟩
    exact aux.mono fun g hg j w => hg _ (Set.mem_iUnion.mpr ⟨j,w,rfl⟩)
  have outside (P : Γ → Prop) (h : ∀ᶠ g in cofinite, P g) : ∃ v ∈ T, P v.1⁻¹ := by
    rw [Filter.Eventually, mem_cofinite] at h
    by_contra! hbad
    exact hi (((h.image (fun g => g⁻¹)).prod (Set.finite_univ (α := L))).subset
      fun v hv => ⟨⟨v.1⁻¹,hbad v hv,inv_inv _⟩,trivial⟩)
  obtain ⟨v,hv,hgood⟩ := outside _ ((ev y).and (ev z))
  obtain ⟨u,hu,hu'⟩ := hgood.1 v.2 (v.1⁻¹ • x)
  obtain ⟨w,hw,hw'⟩ := hgood.2 v.2 (v.1⁻¹ • x)
  exact hu.symm.trans ((he v hv u).trans (hu'.trans (hw'.symm.trans ((he v hv w).symm.trans hw))))


variable [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y] {k m : ℤ}

/-- The precise input from Lemma 7 specialized to constant outdegree k+1.
Each T is the component at (1,l), independent of the point in Y.
Equivariance writes its coefficients using just the identity layers. -/
def Descended (Γ X Y L : Type*) [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Γ X] [MulAction Γ Y] [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y]
    [Fintype L] (k m : ℤ) : Prop :=
  ∃ a : L → C(X × Y, ℤ),
    (∀ x l, ∃ T : Set (Γ × L), T.Infinite ∧
      ∀ v ∈ T, ∀ y : Y, a l (x,y) = a v.2 (v.1⁻¹ • x, v.1⁻¹ • y)) ∧
    m • (1 : C(X × Y, ℤ)) - k • ∑ l, a l ∈ differences Γ (X × Y)


/-- Proposition 8 after the descent of Lemma 7. We only use that Y has
infinite period. Integrate over X first, avoiding any denominator bound. -/
theorem dvd_of_descent [Nonempty Y] (hm : Mixing Γ Y) (μ : Charge Γ X ℤ)
    (hy : period Γ Y = 0) (hd : Descended Γ X Y L k m) : k ∣ m := by
  obtain ⟨a,ha,h⟩ := hd
  let y₀ : Y := Classical.arbitrary Y
  let b : C(X, ℤ) := (∑ l, a l).comp ⟨fun x => (x,y₀), continuous_id.prodMk continuous_const⟩
  let φ : C(Y × X, X × Y) := ⟨Prod.swap,continuous_swap⟩
  have h' := μ.project_mem (differences_pullback φ (fun _ _ => rfl) h)
  have eq : μ.project ((m • (1 : C(X × Y, ℤ)) - k • ∑ l, a l).comp φ) =
      (m - k * μ.val b) • (1 : C(Y, ℤ)) := by
    ext y
    let f := (slices (ClopenCharge.asLocal
      ((m • (1 : C(X × Y, ℤ)) - k • ∑ l, a l).comp φ)) y).toContinuousMap
    change μ.val f = _
    have ef : f = m • (1 : C(X, ℤ)) - k • b := by
      ext x
      change (m • (1 : C(X × Y, ℤ)) - k • ∑ l, a l) (x,y) = _
      simp only [sub_apply, smul_apply, one_apply,
        b, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      congr 2
      rw [sum_apply, sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      obtain ⟨T,hi,he⟩ := ha x l
      exact independent hm a x l T hi he y y₀
    rw [ef, map_sub, map_zsmul, map_zsmul, μ.unit]
    simp
  rw [eq] at h'
  exact ⟨μ.val b, sub_eq_zero.mp ((period_zero_iff Γ Y).mp hy _ h')⟩

end Paper5.Forest
