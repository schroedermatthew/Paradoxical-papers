import Paper2.PushCharges

/-! Match equally numerous occurrences of each edge kind on the two
sides. Natural masses are implemented by finite fibers. -/

noncomputable section
open Classical
namespace Paper2.Rooted

variable {S K I W : Type} {d : ℕ}

private theorem pair_of_equiv {P : Type} (u : P → Prop) (b : P → Bool)
    (e : {p // u p ∧ b p = false} ≃ {p // u p ∧ b p = true}) :
    ∃ f : P → P, Function.Involutive f ∧ (∀ p, ¬ u p → f p = p) ∧
      ∀ p, u p → u (f p) ∧ b (f p) ≠ b p := by
  let f (p : P) := if h : u p ∧ b p = false then (e ⟨p,h⟩).val
    else if h : u p ∧ b p = true then (e.symm ⟨p,h⟩).val else p
  have h₁ (p) (h : u p ∧ b p = false) : f p = (e ⟨p,h⟩).val := dite_eq_left h
  have h₂ (p) (h : u p ∧ b p = true) : f p = (e.symm ⟨p,h⟩).val := by
    have hn : ¬(u p ∧ b p = false) := by simp [h.2]
    unfold f
    rw [dite_eq_right hn,dite_eq_left h]
  have h₀ (p) (h : ¬u p) : f p = p := by simp [f,h]
  refine ⟨f,fun p => ?_,h₀,fun p hp => ?_⟩
  · by_cases hp : u p
    · cases hb : b p with
      | false =>
        rw [h₁ p ⟨hp,hb⟩,h₂ _ (e _).property,e.symm_apply_apply]
      | true =>
        rw [h₂ p ⟨hp,hb⟩,h₁ _ (e.symm _).property,e.apply_symm_apply]
    · rw [h₀ _ hp,h₀ _ hp]
  · cases hb : b p with
    | false =>
      rw [h₁ p ⟨hp,hb⟩]
      exact ⟨(e _).property.1,by rw [(e _).property.2]; decide⟩
    | true =>
      rw [h₂ p ⟨hp,hb⟩]
      exact ⟨(e.symm _).property.1,by rw [(e.symm _).property.2]; decide⟩

namespace Menu
variable (M : Menu S K I d) [Fintype W] (s : W → S) (w : W → ℕ)

def incidence (b : Bool) (k : M.tags) :=
  ∑ i, if M.rules.has (s i) k ∧ M.side (s i) = b then w i else 0

theorem fiber_card (b : Bool) (k : M.tags) :
    Fintype.card {p : Σ i, Fin (w i) // M.rules.has (s p.1) k ∧ M.side (s p.1) = b} =
      M.incidence s w b k := by
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma,incidence]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : M.rules.has (s i) k ∧ M.side (s i) = b <;> simp [h]

theorem sum_kind (u : S) (k : M.tags) :
    (∑ j, if M.entry u j = k.val then 1 else 0 : ℕ) = if M.rules.has u k then 1 else 0 := by
  by_cases h : M.rules.has u k
  · rw [ite_eq_left h]
    obtain ⟨j,hj⟩ := h
    rw [Fintype.sum_eq_single j,ite_eq_left hj]
    intro i hi
    apply ite_eq_right
    intro he
    have hx := M.agrees u i (he.symm ▸ k.property.1)
    have hy := M.agrees u j (hj.symm ▸ k.property.1)
    rw [he] at hx
    rw [hj] at hy
    exact hi (M.distinct _ (hx.symm.trans hy))
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun hj => h ⟨j,hj⟩)

theorem incidence_eq (b : Bool) (k : M.tags) :
    M.incidence s w b k =
      ∑ j, ∑ i, if M.side (s i) = b then
        w i * (if M.entry (s i) j = k.val then 1 else 0) else 0 := by
  rw [Finset.sum_comm,incidence]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : M.side (s i) = b
  · simp only [h,ite_true,and_true,← Finset.mul_sum,M.sum_kind]
    split <;> simp
  · simp [h]

/-- Realize balanced incidence counts by involutions of the finite fibers. -/
theorem scheme_of_balance (hb : ∀ k, M.incidence s w false k = M.incidence s w true k) :
    ∃ A : Scheme M (Σ i, Fin (w i)), ∀ p, A.label p = s p.1 := by
  let P := Σ i, Fin (w i)
  have pair (k : M.tags) := pair_of_equiv (fun p : P => M.rules.has (s p.1) k)
    (fun p => M.side (s p.1)) (Fintype.equivOfCardEq (by
      rw [M.fiber_card,M.fiber_card,hb]))
  choose f hin hoff hon using pair
  exact ⟨⟨fun p => s p.1,f,hin,hoff,hon⟩,fun _ => rfl⟩

variable [Finite S] [TopologicalSpace S] [DiscreteTopology S]

theorem charge_of_balance
    (hb : ∀ k, M.incidence s w false k = M.incidence s w true k) :
    ∃ μ : Set M.rules.Full → ℚ, ClopenCharge μ ∧
      (∀ i U, IsClopen U → μ U = μ (M.graph.turn i '' U)) ∧
      ∀ (U : Set M.rules.Full) (h : W → Prop),
        (∀ i x, M.state x = s i → (x ∈ U ↔ h i)) →
        μ U = ∑ i, if h i then (w i : ℚ) else 0 := by
  obtain ⟨A,hA⟩ := M.scheme_of_balance s w hb
  obtain ⟨μ,hμ,hi,hp⟩ := A.charge
  refine ⟨μ,hμ,hi,fun U h he => ?_⟩
  rw [hp U (fun p => h p.1) (fun p x hx => he p.1 x (hx.trans (hA p))),Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by by_cases hx : h i <;> simp [hx]

end Menu
end Paper2.Rooted
