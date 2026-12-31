import Paper8.FiberAssembly
import Paper8.FiberLabels
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! §8.5. Give each compact member and each model its own block of
indices from a single infinite sequence. Take a finite subcover only
after all projected destinations have been separated. -/

open Set
namespace Paper8.Fiber
variable {G X Y P : Type} [Group G] [MulAction G X] [MulAction G Y]
    [MetricSpace X] [MetricSpace P] [ContinuousConstSMul G X] {y : Y}
    {ρ : X → Y} {D : Finset G} {t : ℕ → G} {V : Set X}

theorem all_blocks [CompactSpace P] [MulAction (MulAction.stabilizer G y) P]
    (e : P → X) (hc : Continuous e) (hi : Function.Injective e)
    (he : ∀ (h : MulAction.stabilizer G y) p, e (h • p) = h.val • e p)
    (hP : ∀ p, ρ (e p) = y) (eqv : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hv : IsOpen V) (hd : ReturnCover D V) (ht : Apart D y t)
    (lmw : LMWClopen (MulAction.stabilizer G y))
    (ha : TopologicallyAmenable (MulAction.stabilizer G y) P)
    (models : Modeled (MulAction.stabilizer G y) (univ : Set P)) :
    ComparesOn G (range e) V := by
  classical
  obtain ⟨I,ci,M,cov⟩ := models
  let k := D.card
  obtain ⟨color⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card (Fin (2^k)) by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact Nat.lt_two_pow_self.le)
  obtain ⟨idx,inj⟩ := Countable.exists_injective_nat (I × Fin (3^k))
  let slot (i : I) : Fin (3^k) ↪ ℕ :=
    ⟨fun m => idx (i,m),fun _ _ h => congrArg Prod.snd (inj h)⟩
  let R (i : I) := range fun a : Fin (3^k) × D => a.2.val • t (slot i a.1) • y
  have dis (i j : I) (z : Y) (hi : z ∈ R i) (hj : z ∈ R j) : i = j := by
    obtain ⟨a,rfl⟩ := hi
    obtain ⟨b,h⟩ := hj
    exact congrArg Prod.fst (inj (ht _ _ _ a.2.property _ b.2.property h.symm))
  rw [← image_univ]
  exact assemble hc hv (fun i => {x | (M i).single x}) R isCompact_univ cov dis
    (fun i => one_block e hc hi he hP eqv hv hd ht lmw ha color (slot i) (M i))

/-- The fiber as a compact subspace carrying the stabilizer action. -/
def space (he : ∀ (g : G) x, ρ (g • x) = g • ρ x) (y : Y) :
    SubMulAction (MulAction.stabilizer G y) X where
  carrier := ρ ⁻¹' {y}
  smul_mem' h _ hx := by
    change ρ (h.val • _) = y
    rw [he,show ρ _ = y from hx]
    exact h.property

theorem compare_of_models [MetricSpace Y] [Infinite Y] [CompactSpace X]
    (hm : MulAction.IsMinimal G X) (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    (lmw : LMWClopen (MulAction.stabilizer G y))
    (ha : TopologicallyAmenable (MulAction.stabilizer G y) (space he y))
    (models : Modeled (MulAction.stabilizer G y) (univ : Set (space he y)))
    (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let : CompactSpace (space he y) := isCompact_iff_compactSpace.mp
    (show IsCompact (ρ ⁻¹' ({y} : Set Y)) from (isClosed_singleton.preimage hc).isCompact)
  obtain ⟨D,hd⟩ := exists_return_cover ((minimal_iff_hits G X).mp hm) hv hne
  obtain ⟨t,ht⟩ := apart_sequence hm hc hs he D y
  have h := all_blocks (Subtype.val : space he y → X) continuous_subtypeVal
    Subtype.val_injective (fun _ _ => rfl) (fun p => p.property)
    he hv hd ht lmw ha models
  have e : range (Subtype.val : space he y → X) = ρ ⁻¹' {y} := Subtype.range_coe
  rw [e] at h
  exact reduce hc he hy h

end Paper8.Fiber
