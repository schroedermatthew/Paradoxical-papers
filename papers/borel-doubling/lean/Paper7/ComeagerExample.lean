import Mathlib.Topology.Baire.LocallyCompactRegular
import Paper7.ComeagerGraph
import Paper7.ArrayExample

/-! # Paper 7, §13.3. Nonempty check on the explicit action from §4.1

The four involutions on the two copies of the naturals give a full
matching already. Its direction here is the inverse of the array rule.
-/

noncomputable section
open Set Function
open Paper7.Arrays.Example (Γ X color step step_mul_self color_move)
namespace Paper7.Comeager.Example

local instance (n : ℕ) : MulAction (Γ n) X :=
  MulAction.compHom X (Paper7.Arrays.Example.action n)

local instance (n : ℕ) : ContinuousConstSMul (Γ n) X where
  continuous_const_smul _ := continuous_of_discreteTopology

def endpoint (b : Bool) (x : X) : X := (2*x.1 + b.toNat,!x.2)

theorem full (n : ℕ) (hn : 1 ≤ n) :
    ∃ (C : Set X) (hc : ∀ g : Γ n, ∀ x : X, x ∈ C → g • x ∈ C),
      C.Nonempty ∧ IsGδ C ∧ IsMeagre Cᶜ ∧
      SingleMoves (fun i : Fin (4*n+1) => step n i.succ) C hc := by
  let _ := Paper7.Arrays.Example.countable n
  let gen := fun i : Fin (4*n+1) => step n i.succ
  let a := fun b x => color hn (endpoint b x)
  have act (b x) : gen (a b x) • x = endpoint b x := by
    have he : gen (a b x) • endpoint b x = x := by
      unfold gen a
      rw [color_move]
      rcases x with ⟨k,t⟩
      cases b <;> simp [endpoint]
      omega
    apply MulAction.injective (gen (a b x))
    dsimp only
    rw [he,← mul_smul,show gen (a b x) * gen (a b x) = 1 from step_mul_self _ _,one_smul]
  have small : IsMeagre (univ : Set X)ᶜ := by simp [IsMeagre.empty]
  have hi : InjOn (fun p : Bool × X => gen (a p.1 p.2) • p.2)
      {p : Bool × X | p.2 ∈ (univ : Set X)} := by
    rintro ⟨b,k,t⟩ _ ⟨c,m,z⟩ _ h
    change gen (a b (k,t)) • (k,t) = gen (a c (m,z)) • (m,z) at h
    rw [act,act] at h
    cases b <;> cases c <;> simp [endpoint] at h ⊢ <;> grind
  have hs : ∀ y ∈ (univ : Set X), ∃ b x, x ∈ (univ : Set X) ∧ gen (a b x) • x = y := by
    rintro ⟨k,t⟩ _
    refine ⟨decide (k%2 = 1),(k/2,!t),trivial,?_⟩
    rw [act]
    simp [endpoint]
    by_cases h : k % 2 = 1 <;> simp [h] <;> omega
  obtain ⟨C,hc,hg,hm,d,hd,hin,hsur⟩ := refine_matching gen (fun _ => univ) univ
    (fun _ => small) small a (fun _ _ => (Set.to_countable _).measurableSet) hi hs
  have dc : Dense C := dense_of_mem_residual (by simpa [IsMeagre] using hm)
  exact ⟨C,hc,dc.nonempty,hg,hm,single_moves gen C hc d hd hin hsur⟩

end Paper7.Comeager.Example
