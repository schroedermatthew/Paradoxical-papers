import Paper2.Slots
import Paper2.Portion

/-!
# Paper 2, Sections 1.1 and 2.2. Injections along edges

The capacity offered at a source may exceed the number of copies. Use the
first k slots in a fixed numbering. A target can accommodate all its slots.
At both endpoints we can tell which slots were used by comparing the two rows.
-/

noncomputable section
open Classical Filter Topology

namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I} {k : ℕ}
  {A : Set V} {w : V → I → ℕ}

/-- A choice of source side, with each active edge crossing to the other side. -/
def IsSide (G : Graph V I) (A : Set V) : Prop :=
  ∀ x i, x ∈ G.active i → (G.turn i x ∈ A ↔ x ∉ A)

theorem left_isSide (G : Graph V I) : G.IsSide G.left := fun x i => G.changes i x

theorem right_isSide (G : Graph V I) : G.IsSide G.leftᶜ := by
  intro x i hx
  exact not_congr (G.changes i x hx)

/-- A copy with no instruction is unmatched. -/
abbrev PartialInstructions (I : Type*) (k : ℕ) := Fin k → Option (I × Fin k)

/-- Actual matching instructions covering all copies of the specified side. -/
structure Covers (G : Graph V I) (A : Set V) (u : V → PartialInstructions I k) : Prop where
  active : ∀ x a i b, u x a = some (i,b) → x ∈ G.active i
  back : ∀ x a i b, u x a = some (i,b) → u (G.turn i x) b = some (i,a)
  source : ∀ x ∈ A, ∀ a, ∃ i b, u x a = some (i,b)

variable {u : V → PartialInstructions I k}

/-- Distinct covered copies always have distinct partners. -/
theorem Covers.injective (h : G.Covers A u) {x y : V} {a b c : Fin k} {i j : I}
    (hx : u x a = some (i,c)) (hy : u y b = some (j,c))
    (he : G.turn i x = G.turn j y) : x = y ∧ a = b := by
  have h1 := h.back _ _ _ _ hx
  rw [he, h.back _ _ _ _ hy] at h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  exact ⟨(G.turn _).injective he, rfl⟩

/-- The copies using color `i`, including the extra index `none` for unused copies. -/
def Copies (v : PartialInstructions I k) (i : Option I) :=
  {a : Fin k // (v a).map Prod.fst = i}

instance (v : PartialInstructions I k) (i : Option I) : Fintype (Copies v i) := by
  unfold Copies
  infer_instance

/-- Counts of the real colors omit all unused copies. -/
def partialCounts (v : PartialInstructions I k) (i : I) : ℕ :=
  Fintype.card (Copies v (some i))

theorem copies_spec {v : PartialInstructions I k} {i : I} (a : Copies v (some i)) :
    ∃ b : Fin k, v a.val = some (i,b) := by
  have ha := a.property
  cases he : v a.val with
  | none => simp [he] at ha
  | some q =>
    simp [he] at ha
    exact ⟨q.2, by rw [← ha]⟩

theorem Covers.counts_valid (h : G.Covers A u) : G.Valid (partialCounts ∘ u) := by
  constructor
  · intro x i hx
    change Fintype.card (Copies (u x) (some i)) = 0
    exact Fintype.card_eq_zero_iff.2 ⟨fun a => hx (h.active _ _ _ _ (copies_spec a).choose_spec)⟩
  · intro x i _
    let f : Copies (u x) (some i) → Copies (u (G.turn i x)) (some i) := fun a =>
      ⟨(copies_spec a).choose, by rw [h.back _ _ _ _ (copies_spec a).choose_spec]; rfl⟩
    have hf : ∀ a, u x a.val = some (i,(f a).val) := fun a => (copies_spec a).choose_spec
    have hinj : Function.Injective f := by
      intro a b he
      have h1 := h.back _ _ _ _ (hf a)
      rw [he,h.back _ _ _ _ (hf b)] at h1
      exact Subtype.ext (Prod.mk.inj (Option.some.inj h1)).2.symm
    have hsurj : Function.Surjective f := by
      intro b
      obtain ⟨a,ha⟩ := copies_spec b
      have h1 := h.back _ _ _ _ ha
      rw [G.invol] at h1
      let a' : Copies (u x) (some i) := ⟨a, by rw [h1]; rfl⟩
      refine ⟨a', Subtype.ext ?_⟩
      exact (Prod.mk.inj (Option.some.inj ((hf a').symm.trans h1))).2
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).symm

variable [Fintype I]

/-- Capacity inequalities without regularity, valid for any matching covering a side. -/
structure Capacity (G : Graph V I) (A : Set V) (w : V → I → ℕ) (k : ℕ) : Prop
    extends G.Valid w where
  source : ∀ x ∈ A, k ≤ ∑ i, w x i
  target : ∀ x ∉ A, ∑ i, w x i ≤ k

theorem total_partialCounts (v : PartialInstructions I k) :
    Fintype.card (Copies v none) + ∑ i, partialCounts v i = k := by
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv fun a => (v a).map Prod.fst)
  rw [Fintype.card_sigma, Fintype.sum_option, Fintype.card_fin] at he
  exact he

theorem Covers.capacity (h : G.Covers A u) : G.Capacity A (partialCounts ∘ u) k := by
  refine ⟨h.counts_valid, fun x hx => ?_, fun x _ => ?_⟩
  · have hempty : IsEmpty (Copies (u x) none) := by
      refine ⟨fun a => ?_⟩
      obtain ⟨i,b,h1⟩ := h.source x hx a.val
      have ha := a.property
      simp [h1] at ha
    have ht := total_partialCounts (u x)
    rw [Fintype.card_eq_zero, zero_add] at ht
    exact ht.ge
  · exact (Nat.le_add_left _ _).trans_eq (total_partialCounts (u x))

namespace Capacity

/-- The slot of a copy in a given load row. Indexing beyond the last slot
means that the copy is unused. -/
def slot (r : I → ℕ) (a : Fin k) : Option (I × ℕ) :=
  if h : a.val < ∑ i, r i then
    some ((Perfect.numbering r rfl) ⟨a.val,h⟩).val
  else none

theorem slot_mem {r : I → ℕ} {a : Fin k} {q : I × ℕ} (he : slot r a = some q) :
    q.2 < r q.1 := by
  unfold slot at he
  split at he
  next h =>
    rw [← Option.some.inj he]
    exact (Perfect.numbering r rfl ⟨a.val,h⟩).property
  · contradiction

theorem slot_unique {r : I → ℕ} {a b : Fin k} {q : I × ℕ}
    (ha : slot r a = some q) (hb : slot r b = some q) : a = b := by
  unfold slot at ha hb
  split at ha <;> split at hb <;> try contradiction
  have he := (Perfect.numbering r rfl).injective
    (Subtype.ext (Option.some.inj (ha.trans hb.symm)))
  have hh := congrArg Fin.val he
  exact Fin.ext hh

theorem slot_exists {r : I → ℕ} (hr : ∑ i, r i ≤ k) {q : I × ℕ} (hq : q.2 < r q.1) :
    ∃ b : Fin k, slot r b = some q := by
  let e := Perfect.numbering r rfl
  let a := e.symm ⟨q,hq⟩
  refine ⟨⟨a.val, a.isLt.trans_le hr⟩, ?_⟩
  unfold slot
  rw [dite_eq_left a.isLt]
  exact congrArg (fun z => some z.val) (e.apply_symm_apply ⟨q,hq⟩)

/-- Compare a source slot with a slot of the same rank at the other endpoint. -/
def Agrees (d : (I → ℕ) × (I → I → ℕ)) (a : Fin k) (q : I × Fin k) : Prop :=
  ∃ j, slot d.1 a = some (q.1,j) ∧ slot (d.2 q.1) q.2 = some (q.1,j)

theorem agrees_unique {d : (I → ℕ) × (I → I → ℕ)} {a : Fin k} {q q' : I × Fin k}
    (hq : Agrees d a q) (hq' : Agrees d a q') : q = q' := by
  obtain ⟨i,b⟩ := q
  obtain ⟨i',b'⟩ := q'
  obtain ⟨j,hx,hy⟩ := hq
  obtain ⟨j',hx',hy'⟩ := hq'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hx'))
  exact congrArg (Prod.mk i) (slot_unique hy hy')

/-- At either end, use the slot exactly when the other end also uses it. -/
def choose (k : ℕ) (d : (I → ℕ) × (I → I → ℕ)) : PartialInstructions I k :=
  fun a => if h : ∃ q, Agrees d a q then some h.choose else none

theorem choose_iff {d : (I → ℕ) × (I → I → ℕ)} {a : Fin k} {q : I × Fin k} :
    choose k d a = some q ↔ Agrees d a q := by
  unfold choose
  split
  next h =>
    constructor
    · intro he
      exact Option.some.inj he ▸ h.choose_spec
    · exact fun hq => congrArg some (agrees_unique h.choose_spec hq)
  next h =>
    exact iff_of_false (by simp) fun hq => h ⟨q,hq⟩

theorem covers (h : G.Capacity A w k) (hA : G.IsSide A) :
    G.Covers A (choose k ∘ G.nearRows w) := by
  constructor
  · intro x a i b he
    obtain ⟨j,hx,_⟩ := choose_iff.mp he
    have hj : j < w x i := slot_mem hx
    by_contra hi
    rw [h.off _ _ hi] at hj
    exact Nat.not_lt_zero _ hj
  · intro x a i b he
    obtain ⟨j,hx,hy⟩ := choose_iff.mp he
    refine choose_iff.mpr ⟨j,hy,?_⟩
    change slot (w (G.turn i (G.turn i x))) a = some (i,j)
    rw [G.invol]
    exact hx
  · intro x hx a
    have ha := a.isLt.trans_le (h.source x hx)
    obtain ⟨⟨i,j⟩,hs⟩ : ∃ q, slot (w x) a = some q := by
      unfold slot
      rw [dite_eq_left ha]
      exact ⟨_,rfl⟩
    have hj : j < w x i := slot_mem hs
    have hi : x ∈ G.active i := by
      by_contra hi
      rw [h.off _ _ hi] at hj
      exact Nat.not_lt_zero _ hj
    have ht := h.target (G.turn i x) (fun hy => (hA x i hi).mp hy hx)
    rw [← h.symm x i hi] at hj
    obtain ⟨b,hb⟩ := slot_exists ht (q := (i,j)) hj
    exact ⟨i,b,choose_iff.mpr ⟨j,hs,hb⟩⟩

end Capacity

omit [Fintype I] in
/-- The source copies of a partial matching inject along edges into the
opposite side. Reverse instructions witness uniqueness at the image. -/
theorem Covers.exists_injection (h : G.Covers A u) (hA : G.IsSide A) :
    ∃ f : A × Fin k → (Aᶜ : Set V) × Fin k, Function.Injective f ∧
      ∀ p, ∃ i, u p.1 p.2 = some (i,(f p).2) ∧ G.turn i p.1 = (f p).1 := by
  have hs : ∀ p : A × Fin k, ∃ i b, u p.1 p.2 = some (i,b) :=
    fun p => h.source _ p.1.property p.2
  choose i b hb using hs
  have ht (p : A × Fin k) : G.turn (i p) p.1 ∈ (Aᶜ : Set V) :=
    fun hy => (hA _ _ (h.active _ _ _ _ (hb p))).mp hy p.1.property
  let f : A × Fin k → (Aᶜ : Set V) × Fin k :=
    fun p => (⟨G.turn (i p) p.1, ht p⟩, b p)
  refine ⟨f, fun p q he => ?_, fun p => ⟨i p,hb p,rfl⟩⟩
  have he1 : G.turn (i p) p.1 = G.turn (i q) q.1 := congrArg (fun z => z.1.val) he
  have he2 : b p = b q := congrArg Prod.snd he
  have hp := hb p
  rw [he2] at hp
  obtain ⟨h1,h2⟩ := h.injective hp (hb q) he1
  exact Prod.ext (Subtype.ext h1) h2

/-- Clopen coverage of either side in the paper is equivalent to the offered
capacities used in the load form of Proposition 2. -/
theorem offers_iff_covers (hA : G.IsSide A) (k : ℕ) :
    (∃ w, G.Offers A w k) ↔
      ∃ u : V → PartialInstructions I k, G.Covers A u ∧ IsLocallyConstant u := by
  constructor
  · rintro ⟨w,h⟩
    have hw : G.Capacity A w k := ⟨h.toValid,h.source,h.target⟩
    exact ⟨_, hw.covers hA, (G.nearRows_lc h.lc).comp _⟩
  · rintro ⟨u,h,hl⟩
    exact ⟨_, h.counts_valid, hl.comp partialCounts, h.capacity.source, h.capacity.target⟩

/-- Coverage with Baire class one instructions. -/
theorem baire_coverage_iff (hA : G.IsSide A) (k : ℕ) :
    (∃ w, G.Capacity A w k ∧ BaireOne w) ↔
      ∃ u : V → PartialInstructions I k, G.Covers A u ∧ BaireOne u := by
  constructor
  · rintro ⟨w,h,hw⟩
    obtain ⟨a,ha,hl⟩ := G.nearRows_baire hw
    exact ⟨_, h.covers hA, (fun n => Capacity.choose k ∘ a n), fun n => (ha n).comp _,
      fun x => (hl x).mono fun _ he => congrArg (Capacity.choose k) he⟩
  · rintro ⟨u,h,a,ha,hl⟩
    exact ⟨_, h.capacity, (fun n => partialCounts ∘ a n), fun n => (ha n).comp _,
      fun x => (hl x).mono fun _ he => congrArg partialCounts he⟩

/-- Coverage with Borel instructions. The finite set of partial instruction
rows has the discrete measurable structure, including the unused slots. -/
theorem borel_coverage_iff [MeasurableSpace V] [BorelSpace V] (hA : G.IsSide A) (k : ℕ) :
    (∃ w, G.Capacity A w k ∧ Measurable w) ↔
      ∃ u : V → PartialInstructions I k, G.Covers A u ∧
        @Measurable V (PartialInstructions I k) _ ⊤ u := by
  let : MeasurableSpace (PartialInstructions I k) := ⊤
  constructor
  · rintro ⟨w,h,hw⟩
    exact ⟨_, h.covers hA, (measurable_of_countable (Capacity.choose k)).comp
      (G.nearRows_measurable hw)⟩
  · rintro ⟨u,h,hu⟩
    have hm : Measurable (partialCounts (I := I) (k := k)) := measurable_from_top
    exact ⟨_, h.capacity, hm.comp hu⟩

end Paper2.Graph
