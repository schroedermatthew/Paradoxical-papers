import Mathlib.Data.ENat.Lattice
import Paper7.RecurrentConsequences

/-! # §1.1. The threshold as an extended natural, including infinity -/

noncomputable section
namespace Paper7.Copies

def threshold (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] : ℕ∞ :=
  ⨅ k : {k : ℕ // 1 ≤ k ∧ Packs G X (2*k) k}, (k.val : ℕ∞)

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

theorem threshold_top : threshold G X = ⊤ ↔ ∀ k, 1 ≤ k → ¬ Packs G X (2*k) k := by
  constructor
  · intro h k hk p
    have a : threshold G X ≤ k :=
      iInf_le (fun j : {j : ℕ // 1 ≤ j ∧ Packs G X (2*j) j} => (j.val : ℕ∞)) ⟨k,hk,p⟩
    exact (ENat.natCast_ne_top k) (top_unique (h ▸ a))
  · intro h
    let : IsEmpty {k : ℕ // 1 ≤ k ∧ Packs G X (2*k) k} :=
      ⟨fun k => h k.val k.prop.1 k.prop.2⟩
    exact iInf_of_empty _

theorem threshold_eq {n : ℕ} (hn : 1 ≤ n)
    (d : ∀ k, 1 ≤ k → (Packs G X (2*k) k ↔ n ≤ k)) : threshold G X = n := by
  refine le_antisymm ?_ (le_iInf fun k => ?_)
  · exact iInf_le (fun j : {j : ℕ // 1 ≤ j ∧ Packs G X (2*j) j} => (j.val : ℕ∞))
      ⟨n,hn,(d n hn).mpr le_rfl⟩
  · exact Nat.cast_le.mpr ((d _ k.prop.1).mp k.prop.2)

theorem Spectrum.value [TopologicalSpace X] {n : ℕ} (s : Spectrum G X n) (hn : 1 ≤ n) :
    threshold G X = n := threshold_eq hn s.doubling

open Arrays.Example (Γ T)
theorem tests (n : ℕ) (hn : 2 ≤ n) :
    threshold (Γ n) (TreeGame.X n) = n ∧ threshold (Γ n) (T n) = n := by
  obtain ⟨_,a,b⟩ := theoremA_consequences n hn
  exact ⟨a.value (by omega),b.value (by omega)⟩

end Paper7.Copies
