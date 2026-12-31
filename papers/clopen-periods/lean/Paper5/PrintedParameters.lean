import Paper5.AlgebraCounts
import Paper5.ChargeExact
import Paper5.ColorLayers
import Paper5.ColorRepair
import Paper5.ReductionMetric
import Paper5.AraExel
import Paper5.Realization

/-! # §§2, 3, 5, 11 and 14. Statements at the printed parameters -/

open Paper5 TopologicalSpace
namespace Paper5.Printed
open scoped Classical

-- Pull both endpoint labels back from the compactification in §2.1.
theorem labeled_traces {Γ X : Type*} [Group Γ] [MulAction Γ X] (A : SetSystem Γ X) {m n : ℕ}
    (p : A.Pieces m n) :
    ∃ (J : Type) (_ : Fintype J) (U : J → Fin m → Fin n → Set X) (g : J → Γ),
    (∀ i a b, U i a b ∈ A.sets) ∧
    (∀ x a, ∑ t : J × Fin n, stack (U t.1 a t.2) 1 x = 1) ∧
    (∀ y b, ∑ t : J × Fin m, stack (U t.1 t.2 b) 1 ((g t.1)⁻¹ • y) = 1) := by
  obtain ⟨J,f,U,g,c,l,r⟩ := (A.pieces_iff m n).mp p
  refine ⟨J,f,fun i a b => A.point ⁻¹' U i a b,g,fun i a b => A.trace_mem ⟨_,c i a b⟩,?_,?_⟩
  · intro x a
    have h := l (A.point x) a
    rw [stack_univ] at h
    exact h
  · intro y b
    have h := r (A.point y) b
    rw [stack_univ] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro t _
    apply if_congr _ rfl rfl
    rw [Set.mem_preimage,A.point_smul]
    exact ⟨fun hx => ⟨_,hx,by rw [motion_apply,smul_inv_smul]⟩,fun ⟨z,hz,e⟩ => by
      rw [←e,motion_apply,inv_smul_smul]
      exact hz⟩

-- Form the two parts of Proposition 6 on one chosen space.
theorem proposition6_both (Γ : Type) [Group Γ] [Countable Γ] (hΓ : ¬Paper1.IsAmenable Γ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nonempty X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Nonempty (ClopenCharge Γ X ℤ) ∧
       ¬HasInvariantProbability Γ X ∧ (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X) := by
  by_cases h : ExactGroup.{0,0} Γ
  · obtain ⟨X,t,n,b,m,z,a,s,μ,hp,ha⟩ := proposition6_exact Γ hΓ h
    exact ⟨X,t,n,b,m,z,a,s,μ.map Charge.toClopen,hp,fun _ => ha⟩
  · obtain ⟨X,t,n,b,m,z,a,s,μ,hp⟩ := Paper5.proposition6 Γ hΓ
    exact ⟨X,t,n,b,m,z,a,s,μ.map Charge.toClopen,hp,fun e => (h e).elim⟩

open Paper5.Cayley

-- Specialize the more general estimates back to positive integral parameters.
theorem lemma14a {Γ : Type} [Group Γ] (S : Finset Γ) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (C : ℤ) (hc : 1 ≤ C) (η l : ℝ) (_hl : 0 < l) (lt : l < (C : ℝ) * η)
    (exp : ∀ U : Finset Γ, η * U.card ≤ boundary S U) (B : Finset Γ) :
    ∃ A : Finset Γ, B ⊆ A ∧ Good S (C : ℝ) l A := by
  have c : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ C by omega)
  exact good_superset sym c lt exp B

theorem lemma16 {Γ : Type} [Group Γ] (S : Finset Γ) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (C k : ℤ) (_hc : 1 ≤ C) (hk : 1 ≤ k) (P : Set Γ) (f : Γ → Γ → ℤ)
    (hf : Valid S C f) (cross : Crosses S C P f)
    (margin : ∃ l : ℝ, (k : ℝ) < l ∧ Good S (C : ℝ) l P)
    (bal : ∃ T : Finset Γ, Balanced S k P f T) :
    (∃ g, Valid S C g ∧ Modifies S P f g ∧ ∀ x, divAt S g x = k) ∧
    ∀ g, Valid S C g → Modifies S P f g → (∀ x, divAt S g x = k) →
      ∀ v ∉ P, ∀ w ∉ P, Connected S v w → FreePath S C P g v w := by
  obtain ⟨l,lt,hg⟩ := margin
  obtain ⟨T,ht⟩ := bal
  exact Cayley.lemma16 sym hf hg lt (by omega) cross ht


-- Lemma 14(b) at the quotient threshold and with the full proper metric.
theorem lemma14b {Γ : Type} [Group Γ] (S : Finset Γ) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (D : Reduction.Proper S) (C : ℤ) (hc : 1 ≤ C) (η l δ : ℝ)
    (lt : l < (C : ℝ) * η) (hd : 0 < δ) (hl : δ < l)
    (exp : ∀ U : Finset Γ, η * U.card ≤ boundary S U)
    (A : Finset Γ) (ha : Good S (C : ℝ) l A)
    (r m a : ℕ) (F : Fin r → Finset Γ) (size : ∀ i, (F i).card ≤ m)
    (bound : (C : ℝ) * S.card * m / δ ≤ a)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, 2*a < D.d x y) :
    ∃ R : Finset Γ, A ∪ Finset.univ.biUnion F ⊆ R ∧ Good S (C : ℝ) (l-δ) R ∧
      ∀ x ∈ R \ A, ∃ i, ∃ y ∈ F i, D.d x y ≤ a := by
  have c : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ C by omega)
  have b : (C : ℝ) * S.card * m ≤ δ * a := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp bound
  simpa using enlarge_good sym D.toDistance c lt hd hl exp ha Finset.univ F
    (fun i _ => size i) b (fun i _ j _ => sep i j)

-- Lemma 14(c) for a finite sequence of families and integral capacity.
theorem lemma14c {Γ : Type} [Group Γ] (S : Finset Γ) (_sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (D : Reduction.Proper S) (C : ℤ) (hc : 1 ≤ C) (η l : ℝ)
    (hl : 0 < l) (lt : l < (C : ℝ) * η)
    (exp : ∀ U : Finset Γ, η * U.card ≤ boundary S U)
    (n : ℕ) (F : ℕ → Set (Finset Γ)) (δ : ℕ → ℝ) (b : ℕ → ℕ)
    (good : ∀ i < n, ∀ A ∈ F i, Good S (C : ℝ) l A)
    (hd : ∀ i < n, 0 < δ i)
    (bound : ∀ i < n, (C : ℝ) * S.card / δ i ≤ b i)
    (sep : ∀ i j, i ≤ j → j < n → Separated D.toDistance (F i) (F j) (b i)) :
    Good S (C : ℝ) (l - ∑ i ∈ Finset.range n, δ i) (holes (⋃ i < n, F i)) := by
  have c : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ C by omega)
  exact Cayley.lemma14c D.toDistance c hl lt exp n F δ b good hd bound sep

/-- Proposition 2 on the same group and space for all parameters. -/
theorem proposition2 (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ∃ (_ : MulAction (FreeGroup ℕ) (ℕ → Bool))
      (_ : ContinuousConstSMul (FreeGroup ℕ) (ℕ → Bool)),
      period (FreeGroup ℕ) (ℕ → Bool) = k ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → (Equidecomp (FreeGroup ℕ) (ℕ → Bool) i j ↔
        q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i) := by
  obtain ⟨a,c,p,h⟩ := Model.proposition2 hq hk
  exact ⟨a,c,p,fun i j _ _ => h i j⟩

end Paper5.Printed
