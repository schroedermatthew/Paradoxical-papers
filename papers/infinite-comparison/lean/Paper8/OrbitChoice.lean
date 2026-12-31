import Mathlib.Data.Fin.Tuple.Basic
import Paper8.OrbitFiniteDefs

/-! §4.2. Fix a generating set before asking for a long list of distinct
orbit points. Its size can therefore enter the growth exponent. -/

open Finset
open scoped Classical
namespace Paper8

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

private theorem orbit_list (H : Subgroup G) (x : X) (n : ℕ)
    (out : ∀ F : Finset X, F.card ≤ n → ∃ g ∈ H, g • x ∉ F) :
    ∃ w : Fin n → G, (∀ i, w i ∈ H) ∧ Function.Injective (fun i => w i • x) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v,hv,hi⟩ := ih (fun F hF => out F (Nat.le_succ_of_le hF))
    let f (i : Fin n) := v i • x
    obtain ⟨g,hg,hg'⟩ := out (univ.image f)
      (card_image_le.trans (by simp))
    have fresh : g • x ∉ Set.range f := by
      rintro ⟨i,e⟩
      exact hg' (mem_image.mpr ⟨i,mem_univ _,e⟩)
    refine ⟨Fin.cons g v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hg
      | succ i => simpa using hv i
    · have eq : (fun i => (Fin.cons (α := fun _ => G) g v i) • x) = Fin.cons (g • x) f := by
        funext i
        cases i using Fin.cases <;> simp [f]
      rw [eq]
      exact Fin.cons_injective_of_injective fresh hi

theorem unbounded_orbit {π : G →* Q} (h : ¬ BoundedKernelOrbits π X) :
    ∃ S : Finset G, (∀ s ∈ S, π s = 1) ∧
      ∀ n : ℕ, ∃ (x : X) (w : Fin n → G),
        (∀ i, w i ∈ Subgroup.closure (S : Set G)) ∧ Function.Injective (fun i => w i • x) := by
  unfold BoundedKernelOrbits at h
  push Not at h
  obtain ⟨S,hs,escape⟩ := h
  refine ⟨S,hs,fun n => ?_⟩
  obtain ⟨x,hx⟩ := escape n
  exact ⟨x,orbit_list _ x n hx⟩

end Paper8
