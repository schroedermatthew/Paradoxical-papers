import Paper5.ColorLimit
import Paper5.Charges
import Paper1.Cantor

/-!
# The final topological argument of §10.5

The stage maps and the recurrence estimate (26) are inputs here. The
conclusions include minimality, absence of isolated points, the exact
period and preservation of any given finite-valued charge.
-/

namespace Paper5.StageLimit

open Set TopologicalSpace

variable {Γ W : Type*} [Group Γ] [TopologicalSpace W] [MulAction Γ W]
  [ContinuousConstSMul Γ W]

/-- The finite return bound passes to the closure with exactly the same
set of allowed translations. -/
theorem hits_closure {D O : Set W} (hO : IsClosed O) {H : Finset Γ}
    (h : ∀ w ∈ D, ∃ g ∈ H, g⁻¹ • w ∈ O) :
    ∀ w ∈ closure D, ∃ g ∈ H, g⁻¹ • w ∈ O := by
  have hc : IsClosed (⋃ g ∈ H, (fun w : W => g⁻¹ • w) ⁻¹' O) :=
    H.finite_toSet.isClosed_biUnion fun g _ => hO.preimage (continuous_const_smul _)
  have hs : D ⊆ ⋃ g ∈ H, (fun w : W => g⁻¹ • w) ⁻¹' O := by
    intro w hw
    obtain ⟨g, hg, hgw⟩ := h w hw
    exact mem_iUnion₂.mpr ⟨g, hg, hgw⟩
  intro w hw
  obtain ⟨g, hg, hgw⟩ := mem_iUnion₂.mp (closure_minimal hs hc hw)
  exact ⟨g, hg, hgw⟩

omit [ContinuousConstSMul Γ W] in
/-- Basis recurrence suffices for minimality of the intersection. -/
theorem minimal_of_hits {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W))
    (O : ℕ → Set (Set W)) (hb : ∀ U : Set W, IsOpen U → ∀ x ∈ (X : Set W), x ∈ U →
      ∃ n, ∃ V ∈ O n, x ∈ V ∧ V ⊆ U)
    (hh : ∀ n, ∀ V ∈ O n, (V ∩ (X : Set W)).Nonempty →
      ∀ y ∈ (Y n : Set W), ∃ g : Γ, g⁻¹ • y ∈ V) : MulAction.IsMinimal Γ X := by
  constructor
  intro y
  apply dense_iff_inter_open.mpr
  intro T ht ht'
  obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp ht
  obtain ⟨x, hx⟩ := ht'
  obtain ⟨n, V, hv, hxv, hsub⟩ := hb U hu x.1 x.2 hx
  have hy : y.1 ∈ (Y n : Set W) := mem_iInter.mp (hlim ▸ (show y.1 ∈ (X : Set W) from y.2)) n
  obtain ⟨g, hg⟩ := hh n V hv ⟨x.1, hxv, x.2⟩ y.1 hy
  exact ⟨g⁻¹ • y, hsub hg, g⁻¹, rfl⟩

theorem cantor_of_free_minimal [Infinite Γ] [Nonempty W] [CompactSpace W]
    [MetrizableSpace W] [ZeroDimensionalSpace W] [MulAction.IsMinimal Γ W]
    (hf : ∀ (g : Γ) (w : W), g • w = w → g = 1) : Paper1.IsCantor W where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton w hw := by
    have hd : DiscreteTopology W := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro z
      obtain ⟨g, hg⟩ := IsOpen.exists_smul_mem Γ z hw (singleton_nonempty w)
      have he : (fun y : W => g • y) ⁻¹' {w} = {z} := by
        ext y
        change g • y = w ↔ y = z
        change g • z = w at hg
        rw [← hg]
        exact (MulAction.injective g).eq_iff
      rw [← he]
      exact hw.preimage (continuous_const_smul _)
    have hi : Function.Injective fun g : Γ => g • w := by
      intro g h he
      change g • w = h • w at he
      have h1 := hf (h⁻¹ * g) w (by rw [mul_smul, he, inv_smul_smul])
      exact (inv_mul_eq_one.mp h1).symm
    let _ : Finite W := finite_of_compact_of_discrete
    exact Infinite.not_finite (Finite.of_injective _ hi)

/-- The two arrows in §§10.3–10.5 give both divisibilities at the limit.
The sources and targets may be different spaces of equal period. -/
theorem period_of_maps [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
    {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W))
    {A B : Type*} [TopologicalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]
    [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
    (f : ∀ n, C(A, Y n)) (hf : ∀ n (g : Γ) x, f n (g • x) = g • f n x)
    (p : C(X, B)) (hp : ∀ (g : Γ) x, p (g • x) = g • p x)
    (he : period Γ A = period Γ B) : period Γ X = period Γ B := by
  apply period_of_stages hY hdec hlim _ (period_dvd_of_map p hp)
  intro n
  rw [← he]
  exact period_dvd_of_map (f n) (hf n)

theorem charge_of_maps [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
    {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W))
    {A R : Type*} [TopologicalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]
    [AddCommGroup R] [One R] [Finite R] (μ : Charge Γ A R)
    (f : ∀ n, C(A, Y n)) (hf : ∀ n (g : Γ) x, f n (g • x) = g • f n x) :
    Nonempty (Charge Γ X R) :=
  charge_of_stages hY hdec hlim (fun n => μ.push (f n) (hf n))

end Paper5.StageLimit
