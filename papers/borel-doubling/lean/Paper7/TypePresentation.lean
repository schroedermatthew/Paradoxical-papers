import Paper7.TypeDisplay

/-! # Paper 7 §§1.1 and 3.6. Presentations by Borel subsets of finite copies

A separating label map identifies a display with its Borel image in
the product. This identification and the concatenation of copy labels
preserve the underlying point, so both use only the identity move.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Types

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {k : ℕ}

/-- The display associated to a Borel subset of k copies. -/
def ofSubset (T : Set (X × Fin k)) (hT : MeasurableSet T) : Display X where
  Y := T
  sb := hT.standardBorel
  pt p := p.val.1
  mp := measurable_fst.comp measurable_subtypeVal
  labels := ⟨k,fun p => p.val.2,measurable_snd.comp measurable_subtypeVal,
    fun _ _ h => Subtype.ext h⟩

/-- Any given separating Borel labels realize a display as a concrete
Borel set, without changing the point coordinate. -/
theorem label_range (A : Display X) (t : A.Y → Fin k) (mt : Measurable t)
    (ht : Injective (fun y => (A.pt y,t y))) :
    ∃ h : MeasurableSet (range fun y => (A.pt y,t y)),
      ∃ e : A.Y ≃ᵐ (ofSubset _ h).Y, ∀ y, (e y).val = (A.pt y,t y) := by
  have emb := (A.mp.prodMk mt).measurableEmbedding ht
  exact ⟨emb.measurableSet_range,emb.equivRange,
    fun y => congrArg Subtype.val (emb.equivRange_apply y)⟩

/-- Passing to displays gives no additional classes of labeled sets. -/
theorem presentation (G : Type) [Group G] [MulAction G X] (A : Display X) :
    ∃ (k : ℕ) (T : Set (X × Fin k)) (hT : MeasurableSet T),
      Related G A (ofSubset T hT) := by
  obtain ⟨k,t,mt,ht⟩ := A.labels
  obtain ⟨h,e,he⟩ := label_range A t mt ht
  refine ⟨k,_,h,e,{1},fun y => ⟨1,Finset.mem_singleton_self _,?_⟩⟩
  change (1 : G) • A.pt y = (e y).val.1
  rw [he,one_smul]

theorem join_copies (G X : Type) [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (i j : ℕ) :
    Related G (join (copies X i) (copies X j)) (copies X (i+j)) := by
  let : BorelSpace (Fin i ⊕ Fin j) := Sparse.borel_sum
  let tags : (Fin i ⊕ Fin j) ≃ᵐ Fin (i+j) :=
    ⟨finSumFinEquiv,measurable_of_finite _,measurable_of_finite _⟩
  let e := (MeasurableEquiv.prodSumDistrib X (Fin i) (Fin j)).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) tags)
  refine ⟨e,{1},fun y => ⟨1,Finset.mem_singleton_self _,?_⟩⟩
  rw [one_smul]
  cases y <;> rfl

end Paper7.Types
