import ExceptionalSets.Main
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # §3. Binary collisions force integrality. -/

noncomputable section
open Polynomial IntermediateField
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

def bits {R : Type*} [Ring R] (z : R) : ∀ n, (Fin n → Bool) → R
  | 0, _ => 0
  | n+1, v => (if v 0 then 1 else 0) + z * bits z n (fun i => v i.succ)

theorem bits_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (z : R)
    (n) (v : Fin n → Bool) : φ (bits z n v) = bits (φ z) n v := by
  induction n with
  | zero => simp [bits]
  | succ n ih => simp [bits,ih,apply_ite φ]

theorem binary_eq (β : ℤ_[p]ˣ) (h n) (v : Fin n → Bool) :
    binary β h n v = bits (β.val ^ h) n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binary,bits,ih]

theorem bits_head {n : ℕ} {v w : Fin (n+1) → Bool} (h : v ≠ w)
    (same : (fun i : Fin n => v i.succ) = (fun i => w i.succ)) : v 0 ≠ w 0 := by
  intro e
  apply h
  funext i
  exact Fin.cases e (congrFun same) i

private theorem extend {R : Type*} [CommRing R] (z : R) (a b : Bool) (x y : R)
    {P : ℤ[X]} (hm : P.Monic) (he : aeval z P = x-y) :
    ∃ Q : ℤ[X], Q.Monic ∧ aeval z Q =
      ((if a then 1 else 0) + z*x) - ((if b then 1 else 0) + z*y) := by
  refine ⟨X*P + C ((if a then 1 else 0) - (if b then 1 else 0)),?_,?_⟩
  · apply (monic_X.mul hm).add_of_left
    apply lt_of_le_of_lt degree_C_le
    rw [degree_eq_natDegree (monic_X.mul hm).ne_zero,natDegree_X_mul hm.ne_zero]
    exact_mod_cast Nat.succ_pos _
  · cases a <;> cases b <;> simp [he] <;> ring

/-- Choose the sign at the last differing digit. Higher equal digits drop out. -/
theorem signed_monic {R : Type*} [CommRing R] (z : R) (n) {v w : Fin n → Bool} (h : v ≠ w) :
    ∃ P : ℤ[X], P.Monic ∧
      (aeval z P = bits z n v - bits z n w ∨ aeval z P = bits z n w - bits z n v) := by
  induction n with
  | zero => exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    by_cases ht : (fun i : Fin n => v i.succ) = (fun i => w i.succ)
    · refine ⟨1,monic_one,?_⟩
      have ne := bits_head h ht
      rw [bits,bits,ht]
      cases a : v 0 <;> cases b : w 0 <;> simp_all
    obtain ⟨P,hm,he|he⟩ := ih ht
    · obtain ⟨Q,hQ,e⟩ := extend z (v 0) (w 0) _ _ hm he
      exact ⟨Q,hQ,.inl e⟩
    · obtain ⟨Q,hQ,e⟩ := extend z (w 0) (v 0) _ _ hm he
      exact ⟨Q,hQ,.inr e⟩

theorem collision_integral (β : ℤ_[p]ˣ) (h : ¬ Independent β 1) :
    IsIntegral ℤ (β.val : ℚ_[p]) := by
  unfold Independent Function.Injective at h
  push Not at h
  obtain ⟨n,v,w,e,hne⟩ := h
  rw [binary_eq,binary_eq,pow_one] at e
  have eq := congrArg PadicInt.Coe.ringHom e
  rw [bits_map,bits_map,PadicInt.Coe.ringHom_apply] at eq
  obtain ⟨P,hm,he⟩ := signed_monic (β.val : ℚ_[p]) n hne
  refine ⟨P,hm,?_⟩
  change aeval (β.val : ℚ_[p]) P = 0
  simpa [eq] using he

end ExceptionalSets
