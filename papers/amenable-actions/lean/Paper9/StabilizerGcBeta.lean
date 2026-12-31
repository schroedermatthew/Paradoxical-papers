import Paper9.StabilizerGcStage

/-! §9. A single finite test for persistence of the finite radicals.
The test selects one witness to infinite order, whenever present,
for each of finitely many conjugation actions. -/

open Set
open scoped Classical
namespace Paper9.OrbitG.Gc
open Embed

variable {G : Type} [Group G] {W P : Subgroup G} [P.Normal]

def beta (u p : G) := p*u*p⁻¹*u⁻¹

theorem beta_mem (u : G) {p : G} (h : p ∈ P) : beta u p ∈ P := by
  unfold beta
  rw [mul_assoc p u, mul_assoc p]
  exact P.mul_mem h (Subgroup.Normal.conj_mem _ (P.inv_mem h) u)

theorem beta_eq (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w)
    {w p : G} (r : G) (hw : w ∈ W) (hp : p ∈ P) : beta (w*r) p = beta r p := by
  have h : r*p⁻¹*r⁻¹ ∈ P := Subgroup.Normal.conj_mem _ (P.inv_mem hp) _
  calc
    beta (w*r) p = p*(w*(r*p⁻¹*r⁻¹))*w⁻¹ := by unfold beta; group
    _ = beta r p := by rw [com _ hw _ h,← mul_assoc p _ w,mul_inv_cancel_right]; unfold beta; group

def Tested (P D : Subgroup G) : Prop :=
  ∀ u : G, (∀ p ∈ P, p ∈ D → IsOfFinOrder (beta u p)) →
    ∀ p ∈ P, IsOfFinOrder (beta u p)

theorem test [Countable G] [W.FiniteIndex] (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w) :
    ∃ k : ℕ, ∀ n ≥ k, Tested P (chain G n) := by
  obtain ⟨R,_,r⟩ := representatives W
  have choose_test (g : G) : ∃ p : G, ∀ q ∈ P, ¬IsOfFinOrder (beta g q) →
      p ∈ P ∧ ¬IsOfFinOrder (beta g p) := by
    by_cases e : ∃ p ∈ P, ¬IsOfFinOrder (beta g p)
    · obtain ⟨p,hp,h⟩ := e
      exact ⟨p,fun _ _ _ => ⟨hp,h⟩⟩
    exact ⟨1,fun q h a => (e ⟨q,h,a⟩).elim⟩
  choose p h using choose_test
  refine ⟨R.sup (fun g => idx (p g))+1,?_⟩
  intro n hn u good q hq
  obtain ⟨g,hg,w,rfl⟩ := r u
  rw [beta_eq com g w.property hq]
  by_contra e
  obtain ⟨m,a⟩ := h g q hq e
  have l : idx (p g) < n := lt_of_le_of_lt (Finset.le_sup (f := fun g => idx (p g)) hg) hn
  have eq := good _ m (chain_mem G _ n l)
  rw [beta_eq com g w.property m] at eq
  exact a eq

end Paper9.OrbitG.Gc
