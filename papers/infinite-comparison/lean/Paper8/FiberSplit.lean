import Paper8.FiberCase
import Paper8.Translates

/-! §8.6. Reserve a distinct nonempty open target for every model. -/

open Set
namespace Paper8.Fiber
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
    [CompactSpace X] [ContinuousConstSMul G X] [Infinite X] {V : Set X}

theorem split (I : Type) [Countable I] (hm : MulAction.IsMinimal G X)
    (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ R : I → Set X, (∀ i, IsOpen (R i) ∧ (R i).Nonempty ∧ R i ⊆ V) ∧
      ∀ i j z, z ∈ R i → z ∈ R j → i = j := by
  classical
  let S := {U : Set X // IsOpen U ∧ U.Nonempty}
  have step (A : S) : ∃ B C : S, B.val ⊆ A.val ∧ C.val ⊆ A.val ∧ Disjoint B.val C.val := by
    obtain ⟨x,hx⟩ := A.property.2
    have he : ∃ y ∈ A.val, y ≠ x := by
      by_contra! h
      exact open_infinite ((minimal_iff_hits G X).mp hm) A.property.1 A.property.2
        ((finite_singleton x).subset fun y hy => h y hy)
    obtain ⟨y,hy,ne⟩ := he
    obtain ⟨U,W,hu,hw,huy,hwx,hd⟩ := t2_separation ne
    exact ⟨⟨A.val ∩ U,A.property.1.inter hu,⟨y,hy,huy⟩⟩,
      ⟨A.val ∩ W,A.property.1.inter hw,⟨x,hx,hwx⟩⟩,inter_subset_left,inter_subset_left,
      hd.mono inter_subset_right inter_subset_right⟩
  choose L R subL subR sep using step
  let A : ℕ → S := Nat.rec ⟨V,hv,hne⟩ (fun _ a => R a)
  have mono : Antitone (fun n => (A n).val) := antitone_nat_of_succ_le fun n => subR (A n)
  let B (n : ℕ) := (L (A n)).val
  have dis {i j : ℕ} (h : i < j) : Disjoint (B i) (B j) :=
    (sep (A i)).mono_right ((subL _).trans (mono (show i + 1 ≤ j from h)))
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  refine ⟨fun i => B (f i),fun i => ⟨(L _).property.1,(L _).property.2,
    (subL _).trans (mono (Nat.zero_le _))⟩,fun i j _ hi hj => hf ?_⟩
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact (disjoint_left.mp (dis h) hi hj).elim
  · exact h
  · exact (disjoint_left.mp (dis h) hj hi).elim

end Paper8.Fiber
