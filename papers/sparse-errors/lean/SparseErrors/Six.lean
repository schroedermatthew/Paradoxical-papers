import SparseErrors.Cover
import SparseErrors.Theorems

/-! # §5.2. A necessary condition on any nonhyperfinite restriction -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


/-- Arbitrarily small incoming bounds suffice for uniform density zero,
irrespective of the recipient set. -/
theorem density_zero {A C : Set X} (t : ∀ h : ℕ, 0 < h →
    ∃ L : Finset G, ∃ m, BorelTransfer L C A h m) (B : ℕ → Finset G) (hf : LeftFolner B) :
    Tendsto (fun j => density C (B j)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (density_nonneg _ _), ?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / ε)
  have pos := (one_div_pos.mpr he).trans hk
  obtain ⟨L,m,s⟩ := t k (Nat.cast_pos.mp pos)
  have w := s.widen (Finset.subset_insert 1 L)
  exact eventually_density_lt w.toIsTransfer Set.Subset.rfl (Finset.mem_insert_self ..)
    hf ((one_div_lt pos he).mpr hk)

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Proposition 6. Select a single missed move from the relation constructed
for the list consisting of X followed by repetitions of A. -/
theorem proposition6 {B : ℕ → Finset G} (hf : LeftFolner B)
    (A : Set X) (ma : MeasurableSet A) (bad : ¬ OnSet G A) :
    ∃ (F : X → X → Prop) (g : G), Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y, F x y → y ∈ MulAction.orbit G x) ∧
      let C := A ∩ errors F {g}
      MeasurableSet C ∧ C ⊆ A ∧ ¬ OnSet G C ∧
      (∀ B : ℕ → Finset G, LeftFolner B → Tendsto (fun j => density C (B j)) atTop (𝓝 0)) ∧
      ∀ h : ℕ, 0 < h → ∃ L : Finset G, ∃ m, BorelTransfer L C A h m := by
  let D := fun i : ℕ => if i = 0 then (Set.univ : Set X) else A
  have md (i) : MeasurableSet (D i) := by
    unfold D
    split
    · exact MeasurableSet.univ
    exact ma
  obtain ⟨F,eqv,mf,hyp,sub,t,_,Z,e,mz,_,_,hz⟩ := theoremsAB hf D (by simp [D]) md
  let C := fun g : G => A ∩ errors F {g}
  have mc (g) : MeasurableSet (C g) := ma.inter (mf.errors_measurable _)
  have ex : ∃ g, ¬ OnSet G (C g) := by
    by_contra! all
    obtain ⟨s,onto⟩ := exists_surjective_nat G
    let V : ℕ → Set X := fun n => Nat.casesOn n Z (fun i => C (s i))
    have mv (i) : MeasurableSet (V i) := by
      cases i
      · exact mz
      exact mc _
    have good (i) : OnSet G (V i) := by
      cases i
      · exact hz
      exact all _
    apply bad
    apply OnSet.cover A V mv good
    intro x hx
    by_cases a : x ∈ Z
    · exact ⟨0,1,by rw [one_smul]; exact a⟩
    have no : x ∉ agreement G F := fun h => a ((e x).mpr ((agreement_iff sub x).mp h))
    have h : x ∈ A \ agreement G F := ⟨hx,no⟩
    rw [agreement_sdiff] at h
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := onto g
    exact ⟨i+1,1,by rw [one_smul]; exact hg⟩
  obtain ⟨g,hg⟩ := ex
  have transfers (h : ℕ) (pos : 0 < h) : ∃ L : Finset G, ∃ m, BorelTransfer L (C g) A h m := by
    obtain ⟨L,m,s,_⟩ := t 1 {g} h pos
    exact ⟨L,m,s⟩
  exact ⟨F,g,eqv,mf,hyp,sub,mc g,Set.inter_subset_left,hg,density_zero transfers,transfers⟩

end SparseErrors
