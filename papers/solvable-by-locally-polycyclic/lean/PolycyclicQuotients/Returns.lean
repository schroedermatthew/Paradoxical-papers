import SolvableProof.Small
import SolvableProof.Returns
import PolycyclicQuotients.Polycyclic

/-! # Products of returns

Let finitely many elements return to a point at a bounded cost. Then the elements of the group that
they generate return to this point too. For finitely many of them there is one bound for the cost,
and it does not depend on the point. The last passage in Section 9.3 uses this. -/

noncomputable section
namespace PolycyclicQuotients
open Subgroup
open scoped Classical Pointwise
open SolvableHyperfinite (Sys)

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  (D : Sys Γ X)

/-- The elements of length at most `n`. -/
def ball (n : ℕ) : Finset Γ := (D.L.finite_ball n).toFinset

omit [MeasurableConstSMul Γ X] in
theorem mem_ball {n : ℕ} {g : Γ} : g ∈ ball D n ↔ D.L.len g ≤ n :=
  (D.L.finite_ball n).mem_toFinset

/-- A product of returns of cost at most `m` returns at a cost that does not depend on the
point. -/
theorem word_bound (E : Set Γ) {g : Γ} (hg : g ∈ closure E) (m : ℕ) :
    ∃ b, ∀ x, (∀ e ∈ E, D.J m x e x) → D.J b x g x := by
  induction hg using closure_induction with
  | mem g hg => exact ⟨m,fun x h => h g hg⟩
  | one => exact ⟨0,fun x _ => .refl D x 0⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨p,hp⟩ := iha
    obtain ⟨q,hq⟩ := ihb
    exact ⟨q+p,fun x h => (hq x h).join (hp x h)⟩
  | inv a _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p,fun x h => (hp x h).rev⟩

/-- One bound for finitely many elements and finitely many possible sets of generators. -/
theorem uniform_words (Λ S : Finset Γ) (m : ℕ) : ∃ b, ∀ E ⊆ Λ, ∀ g ∈ S,
    g ∈ closure (↑E : Set Γ) → ∀ x, (∀ e ∈ E, D.J m x e x) → D.J b x g x := by
  have ex (a : Finset Γ × Γ) : ∃ b, a.2 ∈ closure (↑a.1 : Set Γ) →
      ∀ x, (∀ e ∈ a.1, D.J m x e x) → D.J b x a.2 x := by
    by_cases h : a.2 ∈ closure (↑a.1 : Set Γ)
    · obtain ⟨b,hb⟩ := word_bound D _ h m
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose b hb using ex
  refine ⟨(Λ.powerset ×ˢ S).sup b,fun E hE g hg h x k => ?_⟩
  have mem : (E,g) ∈ Λ.powerset ×ˢ S := Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hE,hg⟩
  exact (hb (E,g) h x k).mono (Finset.le_sup (f := b) mem)

omit [MeasurableConstSMul Γ X] in
/-- The returns of cost at most `m` form a finite set of elements of length at most `m`. -/
theorem seen (H : Subgroup Γ) (m : ℕ) (x : X) : ∃ E ⊆ ball D m,
    (↑E : Set Γ) = {g | g ∈ H ∧ D.J m x g x} := by
  refine ⟨(ball D m).filter fun g => g ∈ H ∧ D.J m x g x,Finset.filter_subset _ _,?_⟩
  ext g
  simp only [Finset.coe_filter,Set.mem_ofPred_eq,and_iff_right_iff_imp]
  exact fun k => (mem_ball D).mpr k.2.len

end PolycyclicQuotients
