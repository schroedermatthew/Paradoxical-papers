import Paper7.PatchExtendColor
import Paper7.Compression

/-! # Paper 7 §11. Merging the new edge swaps with the prescribed involutions

A new occurrence defines both directions of a transposition. At every
other point we use the old involution for that color. The compatibility
condition below says that each new transposition uses two old fixed
points, which makes the two definitions agree on invariant domains.
-/

noncomputable section

open Set Function Classical Paper7.Arrows
open Paper7.Arrays.Example (Alphabet)

namespace Paper7.Patch

variable {n : ℕ} {Y : Type} [MeasurableSpace Y]
    {u : Rule Y n} {F : Set (E Y n)} {d : E Y n → Alphabet n}

def Fresh (u : Rule Y n) (F : Set (E Y n)) (d : E Y n → Alphabet n)
    (i : Alphabet n) (x y : Y) :=
  ∃ a ∉ F, ∃ b, d a = i ∧ site u b a = x ∧ site u (!b) a = y

variable {i : Alphabet n} {x y z : Y}

theorem Fresh.symm (h : Fresh u F d i x y) : Fresh u F d i y x := by
  obtain ⟨a,ha,b,eq,hx,hy⟩ := h
  exact ⟨a,ha,!b,eq,hy,by rw [Bool.not_not]; exact hx⟩

theorem Fresh.unique (h : Fresh u F d i x y) (h' : Fresh u F d i x z)
    (proper : Distinct u F d) : y = z := by
  obtain ⟨a,ha,b,eq,hx,hy⟩ := h
  obtain ⟨a',_,b',eq',hx',hz⟩ := h'
  obtain rfl := proper a ha a' b b' (hx.trans hx'.symm) (eq.trans eq'.symm)
  rw [← hy,← hz]
  have e := hx.trans hx'.symm
  cases b <;> cases b' <;> first | rfl | exact e.symm

theorem Fresh.allowed {G : Type} [Group G] [MulAction G Y] {S : Finset G}
    (h : Fresh u F d i x y) (hs : ∀ a, Lists.Allowed S a.1 (u a).1) :
    Lists.Allowed (S ∪ S.image (fun g => g⁻¹)) x y := by
  obtain ⟨a,_,b,_,rfl,rfl⟩ := h
  obtain ⟨g,hg,e⟩ := hs a
  cases b
  · exact ⟨g,Finset.mem_union_left _ hg,e⟩
  · refine ⟨g⁻¹,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g,hg,rfl⟩),?_⟩
    change g⁻¹ • (u a).1 = a.1
    rw [← e,inv_smul_smul]

/-- To test reachability of a Borel set it suffices to look at the
numbered incidences at x, even for parallel arrows and loops. -/
theorem fresh_preimage [MeasurableEq Y] (mF : MeasurableSet F) (md : Measurable d)
    (i : Alphabet n) {T : Set Y} (mT : MeasurableSet T) :
    MeasurableSet {x | ∃ y, Fresh u F d i x y ∧ y ∈ T} := by
  have eq : {x | ∃ y, Fresh u F d i x y ∧ y ∈ T} =
      ⋃ k : Slot n, ⋃ b : Bool, (atSlot u k ⁻¹' Fᶜ) ∩
        {x | d (atSlot u k x) = i} ∩ {x | site u b (atSlot u k x) = x} ∩
        ((site u (!b) ∘ atSlot u k) ⁻¹' T) := by
    ext x
    constructor
    · rintro ⟨y,⟨a,ha,b,e,hx,hy⟩,ht⟩
      obtain ⟨k,hk⟩ := at_site u a b
      rw [hx] at hk
      refine mem_iUnion₂.mpr ⟨k,b,?_⟩
      simp only [mem_inter_iff,mem_preimage,mem_compl_iff,mem_ofPred_eq,comp_apply,hk]
      exact ⟨⟨⟨ha,e⟩,hx⟩,hy.symm ▸ ht⟩
    · intro h
      obtain ⟨k,b,⟨⟨ha,e⟩,hx⟩,ht⟩ := mem_iUnion₂.mp h
      exact ⟨_,⟨_,ha,b,e,hx,rfl⟩,ht⟩
  rw [eq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun b =>
    (((mF.compl.preimage (measurable_slot u k)).inter
      ((md.comp (measurable_slot u k)) (measurableSet_singleton i))).inter
      (measurableSet_eq_fun ((measurable_site u b).comp (measurable_slot u k))
        measurable_id)).inter
      (mT.preimage ((measurable_site u (!b)).comp (measurable_slot u k)))

def merge (u : Rule Y n) (F : Set (E Y n)) (d : E Y n → Alphabet n)
    (r : Alphabet n → Y → Y) (i : Alphabet n) (x : Y) :=
  if h : ∃ y, Fresh u F d i x y then h.choose else r i x

variable {r : Alphabet n → Y → Y}

theorem original (r : Alphabet n → Y → Y) (h : ¬ ∃ y, Fresh u F d i x y) :
    merge u F d r i x = r i x := dite_eq_right h

theorem Fresh.send (h : Fresh u F d i x y) (proper : Distinct u F d)
    (r : Alphabet n → Y → Y) : merge u F d r i x = y := by
  have hit : ∃ y, Fresh u F d i x y := ⟨y,h⟩
  rw [merge,dite_eq_left hit]
  exact hit.choose_spec.unique h proper

theorem measurable_merge [MeasurableEq Y] (mF : MeasurableSet F) (md : Measurable d)
    (proper : Distinct u F d) (mr : ∀ i, Measurable (r i)) (i : Alphabet n) :
    Measurable (merge u F d r i) := by
  intro T mT
  have eq : merge u F d r i ⁻¹' T =
      ({x | ∃ y, Fresh u F d i x y ∧ y ∈ T}) ∪
        (r i ⁻¹' T \ {x | ∃ y, Fresh u F d i x y ∧ y ∈ (univ : Set Y)}) := by
    ext x
    constructor
    · intro h
      by_cases he : ∃ y, Fresh u F d i x y
      · obtain ⟨y,hy⟩ := he
        exact .inl ⟨y,hy,by rw [← hy.send proper r]; exact h⟩
      · exact .inr ⟨by rw [mem_preimage,← original r he]; exact h,
          by rintro ⟨y,hy,_⟩; exact he ⟨y,hy⟩⟩
    · rintro (⟨y,hy,ht⟩|⟨ht,ne⟩)
      · rw [mem_preimage,hy.send proper r]
        exact ht
      · rw [mem_preimage,original r (show ¬∃ y, Fresh u F d i x y by
          rintro ⟨y,hy⟩; exact ne ⟨y,hy,trivial⟩)]
        exact ht
  rw [eq]
  exact (fresh_preimage mF md i mT).union
    ((mr i mT).diff (fresh_preimage mF md i MeasurableSet.univ))

theorem involutive_merge (proper : Distinct u F d) (ir : ∀ i, Involutive (r i))
    (free : ∀ i x y, Fresh u F d i x y → r i x = x)
    (i : Alphabet n) : Involutive (merge u F d r i) := by
  intro x
  by_cases he : ∃ y, Fresh u F d i x y
  · obtain ⟨y,hy⟩ := he
    rw [hy.send proper r,hy.symm.send proper r]
  have ne : ¬ ∃ y, Fresh u F d i (r i x) y := by
    rintro ⟨y,hy⟩
    have h := free _ _ _ hy
    rw [ir i x] at h
    rw [← h] at hy
    exact he ⟨y,hy⟩
  rw [original r he,original r ne,ir i x]

end Paper7.Patch
