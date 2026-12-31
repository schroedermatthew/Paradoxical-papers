import SparseErrors.Shape

/-! # §3. Multiplicities in the site keys, including actions with stabilizers -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Priority

def count (Q : Finset G) (x z : X) := (Q.filter (fun q => q • x = z)).card

def keys (Q : Finset G) (x : X) : Finset (X × ℕ) :=
  (Q.image (· • x)).biUnion fun z => (Finset.range (count Q x z)).image (Prod.mk z)

omit [MeasurableSpace X] in
theorem key_iff (Q : Finset G) (x z : X) (l : ℕ) :
    (z,l) ∈ keys Q x ↔ l < count Q x z := by
  constructor
  · intro e
    obtain ⟨y,_,h⟩ := Finset.mem_biUnion.mp e
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    cases e
    exact Finset.mem_range.mp hi
  · intro h
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨hq,e⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_image.mpr ⟨q,hq,e⟩,
      Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr h,rfl⟩⟩

omit [MeasurableSpace X] in
theorem keys_card (Q : Finset G) (x : X) : (keys Q x).card = Q.card := by
  let S := Q.image (· • x)
  have disj : (↑S : Set X).PairwiseDisjoint
      (fun z => (Finset.range (count Q x z)).image (Prod.mk z)) := by
    intro z _ y _ ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hw'
    exact ne (congrArg Prod.fst e).symm
  unfold keys
  rw [Finset.card_biUnion disj]
  have e : MapsTo (fun q => q • x) ↑Q ↑S := fun q h => Finset.mem_image_of_mem _ h
  rw [Finset.card_eq_sum_card_fiberwise e]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),Finset.card_range]
  rfl

omit [MeasurableSpace X] in
theorem keys_mono {Q R : Finset G} (h : Q ⊆ R) (x : X) : keys Q x ⊆ keys R x := by
  rintro ⟨z,l⟩ hl
  rw [key_iff] at hl ⊢
  exact hl.trans_le (Finset.card_le_card (Finset.filter_subset_filter _ h))

omit [MeasurableSpace X] in
theorem translated (Q : Finset G) (v : G) (x : X) :
    keys (Q.image (fun q => q*v)) x = keys Q (v • x) := by
  ext ⟨z,l⟩
  rw [key_iff,key_iff]
  have eq : ((Q.image (fun q => q*v)).filter (fun g => g • x = z)) =
      (Q.filter (fun q => q • (v • x) = z)).image (fun q => q*v) := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,e⟩
      exact ⟨q,⟨hq,by rwa [mul_smul] at e⟩,rfl⟩
    · rintro ⟨q,⟨hq,e⟩,rfl⟩
      exact ⟨⟨_,hq,rfl⟩,by rwa [mul_smul]⟩
  unfold count
  rw [eq,Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]

end Priority
end SparseErrors
