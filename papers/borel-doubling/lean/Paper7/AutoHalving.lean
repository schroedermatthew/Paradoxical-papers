import Paper7.AutoHalfPack

/-!
# Paper 7, §4.4. The halving equivalence

The descent uses a packing directly. After padding to a power of two, compose
two adjacent packings, each decreasing the number of copies by one. Regrouping
the composite in pairs gives another adjacent packing for the doubled action.
This avoids a separate Cantor–Bernstein step.
-/

open Set

namespace Paper7.Auto

variable {G X : Type} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]

theorem pack_pad {n m : ℕ} (h : Packs G X (n+1) n) (le : n ≤ m) :
    Packs G X (m+1) m := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact pack_add ih

/-- §4.4. There is an actual compression on a power of two copies. -/
theorem some_power_compresses [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] [BorelSpace X] [ContinuousConstSMul G X] (no : ¬ Flow.HasProbability G X) :
    ∃ k : ℕ, FiniteCompression (G × Equiv.Perm (Fin (2^k))) (X × Fin (2^k)) := by
  obtain ⟨n,h⟩ := Flow.surplus_packs no
  exact ⟨n,copies_compression (pack_pad h Nat.lt_two_pow_self.le)⟩

theorem pack_descend {m : ℕ} (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : Packs G X (2*m+1) (2*m)) :
    Packs (G × Equiv.Perm (Fin 2)) (X × Fin 2) (m+1) m := by
  apply pack_pairs
  rw [show 2*(m+1) = 2*m+1+1 by omega]
  exact pack_compose hg (pack_add h) h

theorem Halving.of_power (H : Halving) (k : ℕ) :
    ∀ (G X : Type) [Group G] [Countable G] [MulAction G X] [TopologicalSpace X]
      [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X]
      [BorelSpace X] [ContinuousConstSMul G X],
      Packs G X (2^k+1) (2^k) → FiniteCompression G X := by
  induction k with
  | zero =>
    intro G X _ _ _ _ _ _ _ _ _ h
    exact compression_of_doubling h
  | succ k ih =>
    intro G X _ _ _ _ _ _ _ _ _ h
    rw [pow_succ'] at h
    apply H G X
    apply ih (G × Equiv.Perm (Fin 2)) (X × Fin 2)
    exact pack_descend (fun g => (continuous_const_smul g).measurable) h

theorem Halving.universal (H : Halving) : UniversalCompression := by
  intro G X _ _ _ _ _ _ _ _ _ no
  rcases isEmpty_or_nonempty X with empty | nonempty
  · exact ⟨fun _ => 1,(finite_singleton (1 : G)).subset (by simp),fun _ => by simp,
      fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  obtain ⟨n,h⟩ := Flow.surplus_packs no
  exact H.of_power n G X (pack_pad h Nat.lt_two_pow_self.le)

/-- §4.4. The universal question is equivalent to two-copy halving. -/
theorem universal_iff_halving : UniversalCompression ↔ Halving :=
  ⟨UniversalCompression.halving,Halving.universal⟩

end Paper7.Auto
