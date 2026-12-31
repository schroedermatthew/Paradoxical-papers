import Paper5.MinimalPeriods
import Paper5.AmenableComparison

/-! # Copy counts for exact nonamenable groups at the end of §15.2 -/
namespace Paper5
open Paper1

variable {Γ : Type} [Group Γ] [Countable Γ]

/-- Congruence of positive copy counts, with modulus zero giving equality. -/
def CopyCounts (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (k : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (Equidecomp Γ X i j ↔ i ≡ j [MOD k])

omit [Countable Γ] in
theorem TopologicallyAmenable.copyCounts {X : Type} [TopologicalSpace X]
    [IsCantor X] [MulAction Γ X] [ContinuousConstSMul Γ X] {k : ℕ}
    (ha : TopologicallyAmenable Γ X) (hp : period Γ X = k) : CopyCounts Γ X k := by
  intro i j hi hj
  rw [ha.equidecomp_iff hi hj, hp, Nat.modEq_iff_dvd]

omit [Countable Γ] in
theorem copyCounts_zero {X : Type} [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (h : CopyCounts Γ X 0) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Equidecomp Γ X i j ↔ i = j := by
  simpa only [Nat.ModEq, Nat.mod_zero] using h i j hi hj

/-- All congruences and equality within a single Borel isomorphism class. -/
theorem borel_copyCounts (hg : ¬IsAmenable Γ) (he : ExactGroup.{0,0} Γ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
      IsFreeAction Γ X ∧ CopyCounts Γ X 0 ∧
      ∀ k : ℕ, 0 < k → ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
        (_ : MeasurableSpace Z) (_ : BorelSpace Z) (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
        IsFreeAction Γ Z ∧ CopyCounts Γ Z k ∧
        ∃ e : X ≃ᵐ Z, ∀ (g : Γ) z, e (g • z) = g • e z := by
  obtain ⟨X,t,c,m,b,a,u,hf,hp,ha,h⟩ := theoremB hg
  refine ⟨X,t,c,m,b,a,u,hf,(ha he).copyCounts hp,?_⟩
  intro k hk
  obtain ⟨Z,s,d,n,r,v,w,f,p,q,e⟩ := h k hk
  exact ⟨Z,s,d,n,r,v,w,f,(q he).copyCounts p,e⟩

/-- Each congruence and equality also occur with every orbit dense. -/
theorem minimal_copyCounts (hg : ¬IsAmenable Γ) (he : ExactGroup.{0,0} Γ) (k : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X),
      IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧ CopyCounts Γ X k := by
  obtain ⟨X,t,c,m,u,hf,hm,hp,ha⟩ := (theoremD hg k).1
  exact ⟨X,t,c,m,u,hf,hm,(ha he).copyCounts hp⟩

end Paper5
