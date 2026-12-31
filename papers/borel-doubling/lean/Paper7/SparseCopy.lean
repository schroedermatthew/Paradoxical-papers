import Mathlib.Algebra.Order.Ring.Nat
import Paper7.SparseSame

/-! # Paper 7, §13.3. Transport of the local Hall condition

The data in a ball include collisions of words, so the map back to the
chosen centre is well defined there even for actions with stabilizers.
One extra step of information covers the entire neighbor set.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W) [Fintype I]

def Local (U : Set W) (x : W) (i : I) (k : ℕ) :=
  ∀ A : Finset W, (∀ a ∈ A, a ∈ U \ {x,C.τ i x}) →
    (∀ a ∈ A, C.Dist x a k) → A.card ≤ (C.N (U \ {x,C.τ i x}) A).card

private def readBack (x z : W) (k : ℕ) (a : W) : W :=
  if h : C.Dist z a k then C.run h.choose x else x

theorem local_of_same {U : Set W} {k : ℕ} {x z : W} (h : C.Same U (k+1) x z)
    (i : I) (H : C.Hall (U \ {x,C.τ i x})) : C.Local U z i k := by
  let F := C.readBack x z (k+1)
  have eval (u : List I) (hu : u.length ≤ k+1) : F (C.run u z) = C.run u x := by
    have e : C.Dist z (C.run u z) (k+1) := ⟨u,hu,rfl⟩
    dsimp only [F,readBack]
    rw [dite_eq_left e]
    exact (h.1 _ _ e.choose_spec.1 hu).mpr e.choose_spec.2
  have mem (w : List I) (hw : w.length ≤ k+1) :
      C.run w x ∈ U \ {x,C.τ i x} ↔ C.run w z ∈ U \ {z,C.τ i z} := by
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact and_congr (h.2 _ hw) (not_congr (or_congr
      (h.1 w [] hw (by simp)) (h.1 w [i] hw (by simp))))
  intro A sub near
  have small : ∀ b ∈ A.image F, b ∈ U \ {x,C.τ i x} := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := near a ha
    rw [eval w (by omega)]
    exact (mem w (by omega)).mpr (sub _ ha)
  have inj : Set.InjOn F ↑A := by
    intro a ha b hb e
    obtain ⟨u,hu,rfl⟩ := near a ha
    obtain ⟨v,hv,rfl⟩ := near b hb
    rw [eval u (by omega),eval v (by omega)] at e
    exact (h.1 u v (by omega) (by omega)).mp e
  have cnt := H (A.image F) small
  rw [Finset.card_image_of_injOn inj] at cnt
  refine cnt.trans (Finset.card_le_card_of_surjOn F ?_)
  intro b hb
  obtain ⟨mb,v,hv,ne,j,eq⟩ := C.mem_N.mp hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨w,hw,rfl⟩ := near a ha
  rw [eval w (by omega)] at ne eq
  subst b
  have le : (j::w).length ≤ k+1 := by simpa using hw
  refine ⟨C.run (j::w) z,C.mem_N.mpr ⟨(mem _ le).mp mb, C.run w z,ha,
    fun e => ne ((h.1 w (j::w) (by omega) le).mpr e), j,rfl⟩,eval _ le⟩

end Paper7.Sparse.Chart
