import Paper6.BaseMain
import Paper5.UniformGraph
import Paper5.TorsionExample

/-! # Choosing the subgroup before the rows in §2.3 -/

namespace Paper6.Base
open Paper5 Paper5.Reduction Paper1 TopologicalSpace
open scoped Pointwise
variable {Γ : Type} [Group Γ]

/-- Applying the expansion criterion on the subgroup itself. -/
theorem nonamenable_of_expansion [Countable Γ] {S : Finset Γ} (h : Expands S) :
    ¬IsAmenable Γ := by
  classical
  let T := insert (1 : Γ) S
  have symm : ∀ s ∈ T, s⁻¹ ∈ T := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl|a
    · simp [T]
    · exact Finset.mem_insert_of_mem (h.symm _ a)
  have left (F : Finset Γ) : 4 * F.card ≤ (T • F).card := by
    apply (h.left F).trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨s,hs,y,hy,rfl⟩ := Finset.mem_mul.mp hx
    exact Finset.mem_smul.mpr ⟨s,Finset.mem_insert_of_mem hs,y,hy,rfl⟩
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let _ : ContinuousConstSMul Γ Γ := ⟨fun _ => continuous_of_discreteTopology⟩
  obtain ⟨P,hp,_⟩ := clopen_decomposition (X := Γ) (J := Fin 2)
    (Finset.mem_insert_self (1 : Γ) S) (by simp)
    (by rw [Fintype.card_fin]; exact expansion_inv symm left)
  exact fun a => corollary82_amenable a le_rfl T P hp

/-- The graph and its generating set are fixed before the period in Case I. -/
def CommonSteps (H : Subgroup Γ) (S : Finset Γ) : Prop :=
  H = Subgroup.closure (S : Set Γ) ∧ Ambient S ∧
  ∀ k : ℕ, 0 < k →
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
      (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
      IsFreeAction Γ Z ∧ period Γ Z = k ∧
        ∃ (M : ℤ) (p : C(Z,FlowSpace S (k : ℤ) M)), Initial S k M p

/-- §2.3. Use a free pair whenever there is one. Otherwise retain the
one-ended graph of Paper 5 with test actions for every positive period. -/
theorem subgroup_choice [Countable Γ] (h : ¬IsAmenable Γ) :
    ∃ H : Subgroup Γ, ¬IsAmenable H ∧
      ((∃ φ : FreeGroup Bool →* Γ, Function.Injective φ ∧ H = φ.range) ∨
        (NoFree Γ ∧ OneEnd H ∧ ∃ S, CommonSteps H S)) := by
  by_cases hfree : ∃ φ : FreeGroup Bool →* Γ, Function.Injective φ
  · obtain ⟨φ,hφ⟩ := hfree
    exact ⟨φ.range,nonamenable_of_free φ.rangeRestrict
      (fun _ _ e => hφ (congrArg Subtype.val e)),.inl ⟨φ,hφ,rfl⟩⟩
  obtain ⟨S,a,models⟩ := common_graph h hfree
  obtain ⟨T,ht,_⟩ := restrict S a.symm a.left
  exact ⟨_,nonamenable_of_expansion ht,.inr ⟨hfree,a.one,S,rfl,a,models⟩⟩

/-- The test actions of Case I on the prescribed base, with no loss of period. -/
theorem CommonSteps.on_base {H : Subgroup Γ} {S : Finset Γ} (h : CommonSteps H S)
    {B : Type} [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
    (hp : Preserves Γ B) (k : ℕ) (hk : 0 < k) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
      (_ : MulAction Γ Z) (_ : ContinuousConstSMul Γ Z),
      IsFreeAction Γ Z ∧ period Γ Z = k ∧ period Γ (B × Z) = k ∧
        ∃ (M : ℤ) (p : C(Z,FlowSpace S (k : ℤ) M)), Initial S k M p := by
  obtain ⟨Z,t,c,a,u,hf,hz,hi⟩ := h.2.2 k hk
  exact ⟨Z,t,c,a,u,hf,hz,(hp Z hf).trans hz,hi⟩

end Paper6.Base
