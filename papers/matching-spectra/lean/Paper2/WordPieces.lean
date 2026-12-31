import Paper2.Embeddings

/-!
# Paper 2, §1.1. Clopen word pieces

A path uses one fixed word on its whole domain. The two stacks count how many
pieces use each endpoint. To compose two families, number the pieces meeting
each intermediate vertex and refine by matching equal numbers.
-/

noncomputable section
open Classical Finset
namespace Paper2.Graph
universe u
variable {V : Type*} {I : Type u} [TopologicalSpace V] {G : Graph V I}
  {A B : Set V} {e f : V ≃ₜ V} {p q r s : V → ℕ}

/-- A single word, with the correct side and active domain at each letter.
There is no disjointness condition at intermediate vertices. -/
inductive WordPath (G : Graph V I) : Set V → (V ≃ₜ V) → Prop where
  | nil (A : Set V) : WordPath G A (Homeomorph.refl V)
  | forward {A : Set V} {i : I} : A ⊆ G.active i ∩ G.left → WordPath G A (G.turn i)
  | backward {A : Set V} {i : I} : A ⊆ G.active i ∩ G.leftᶜ → WordPath G A (G.turn i)
  | trans {A : Set V} {e f : V ≃ₜ V} : WordPath G A e → WordPath G (e '' A) f →
      WordPath G A (e.trans f)

theorem WordPath.restrict (h : G.WordPath A e) (hb : B ⊆ A) : G.WordPath B e := by
  induction h generalizing B with
  | nil => exact .nil _
  | forward hs => exact .forward (hb.trans hs)
  | backward hs => exact .backward (hb.trans hs)
  | trans _ _ ih ig => exact .trans (ih hb) (ig (Set.image_mono hb))

private theorem undo (G : Graph V I) (i : I) : (G.turn i).symm = G.turn i := by
  ext x
  exact (G.turn i).injective (by simp [G.invol])

private theorem back_image (e : V ≃ₜ V) (A : Set V) : e.symm '' (e '' A) = A := by
  rw [← Set.image_comp]
  simp

theorem WordPath.symm (h : G.WordPath A e) : G.WordPath (e '' A) e.symm := by
  induction h with
  | nil => exact .nil _
  | @forward A i hs =>
    rw [undo]
    apply WordPath.backward
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨G.stays _ _ (hs hx).1, fun hl => (G.changes _ _ (hs hx).1).mp hl (hs hx).2⟩
  | @backward A i hs =>
    rw [undo]
    apply WordPath.forward
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨G.stays _ _ (hs hx).1, (G.changes _ _ (hs hx).1).mpr (hs hx).2⟩
  | @trans A e f _ _ ih ig =>
    change G.WordPath ((f ∘ e) '' A) (f.symm.trans e.symm)
    rw [Set.image_comp]
    exact .trans ig (by rw [back_image]; exact ih)

private theorem clopen_move (ha : IsClopen A) (e : V ≃ₜ V) : IsClopen (e '' A) :=
  ⟨e.isClosedMap _ ha.1, e.isOpenMap _ ha.2⟩

section ToRoute

variable [Fintype I]

theorem WordPath.route (h : G.WordPath A e) (ha : IsClopen A) :
    G.Route (stack A 1) (stack (e '' A) 1) := by
  induction h with
  | nil => simpa using Route.refl (G := G) (stack_lc ha 1)
  | forward hs => exact route_one ha hs
  | @backward A i hs =>
    have hs' : G.turn i '' A ⊆ G.active i ∩ G.left := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨G.stays _ _ (hs hx).1, (G.changes _ _ (hs hx).1).mpr (hs hx).2⟩
    have hm := (route_one (clopen_move ha _) hs').symm
    have he : G.turn i '' (G.turn i '' A) = A := by
      conv_lhs => lhs; rw [← G.undo i]
      exact back_image _ _
    rwa [he] at hm
  | @trans A e f _ _ ih ig =>
    change G.Route _ (stack ((f ∘ e) '' A) 1)
    rw [Set.image_comp]
    exact (ih ha).trans (ig (clopen_move ha e))

/-- A finite family, with one unit of stack consumed at each endpoint of each piece. -/
def WordPieces (G : Graph V I) (p q : V → ℕ) : Prop :=
  ∃ (J : Type u) (_ : Fintype J) (A : J → Set V) (e : J → V ≃ₜ V),
    (∀ i, IsClopen (A i) ∧ G.WordPath (A i) (e i)) ∧
    (∀ x, ∑ i, stack (A i) 1 x = p x) ∧ (∀ x, ∑ i, stack (e i '' A i) 1 x = q x)

/-- Any finite family of clopen words moving the required stack counts is a route. -/
theorem route_of_words {J : Type*} [Fintype J] (A : J → Set V) (e : J → V ≃ₜ V)
    (h : ∀ i, IsClopen (A i) ∧ G.WordPath (A i) (e i))
    (hp : ∀ x, ∑ i, stack (A i) 1 x = p x) (hq : ∀ x, ∑ i, stack (e i '' A i) 1 x = q x) :
    G.Route p q := by
  suffices ∀ S : Finset J, G.Route (∑ i ∈ S, stack (A i) 1)
      (∑ i ∈ S, stack (e i '' A i) 1) by
    have hp' : (∑ i, stack (A i) 1) = p := by ext x; simpa [Finset.sum_apply] using hp x
    have hq' : (∑ i, stack (e i '' A i) 1) = q := by ext x; simpa [Finset.sum_apply] using hq x
    simpa only [hp', hq'] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .refl (.const 0)
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ((h i).2.route (h i).1).add ih

theorem WordPieces.route (h : G.WordPieces p q) : G.Route p q := by
  obtain ⟨_, _, A, e, hp, he, hf⟩ := h
  exact route_of_words A e hp he hf

end ToRoute

section Numbering
variable {J : Type*} [Fintype J]

private def slotsOf (v : J → ℕ) : Finset J := univ.filter fun i => v i = 1

private def numberOf (v : J → ℕ) (i : J) : ℕ :=
  if h : i ∈ slotsOf v then (Fintype.equivFin (slotsOf v) ⟨i, h⟩).val else 0

/-- The numbering depends only on which finitely many pieces contain the point. -/
private def number (A : J → Set V) (i : J) (x : V) :=
  numberOf (fun j => stack (A j) 1 x) i

private theorem number_lc (A : J → Set V) (ha : ∀ i, IsClopen (A i)) (i : J) :
    IsLocallyConstant (number A i) :=
  (locallyConstant_pi fun j => stack_lc (ha j) 1).comp (fun v => numberOf v i)

omit [TopologicalSpace V] in
private theorem number_props (A : J → Set V) (x : V) (n : ℕ) :
    (∀ i, x ∈ A i → number A i x < ∑ j, stack (A j) 1 x) ∧
      (n < ∑ i, stack (A i) 1 x → ∃! i, x ∈ A i ∧ number A i x = n) := by
  let v := fun j => stack (A j) 1 x
  let S := slotsOf v
  have hm (i : J) : i ∈ S ↔ x ∈ A i := by simp [S, slotsOf, v, stack]
  have he : Fintype.card S = ∑ i, stack (A i) 1 x := by
    rw [Fintype.card_coe]
    simp [S, slotsOf, v, stack, sum_boole]
  let f := Fintype.equivFin S
  have hn (i : S) : number A i x = (f i).val := dite_eq_left i.property
  rw [← he]
  constructor
  · intro i hi
    rw [hn ⟨i, (hm i).2 hi⟩]
    exact Fin.isLt _
  · intro h
    let i := f.symm ⟨n, h⟩
    refine ⟨i, ⟨(hm _).1 i.property, (hn i).trans (congrArg Fin.val (f.apply_symm_apply _))⟩, ?_⟩
    rintro j ⟨hj, hj'⟩
    have heq : f ⟨j, (hm j).2 hj⟩ = ⟨n,h⟩ := Fin.ext ((hn _).symm.trans hj')
    exact congrArg Subtype.val (f.injective (heq.trans (f.apply_symm_apply _).symm))

end Numbering

omit [TopologicalSpace V] in
private theorem count_split {J : Type*} [Fintype J] (D : J → Set V) (x : V)
    (A : Set V) (hs : ∀ i, x ∈ D i → x ∈ A)
    (hu : x ∈ A → ∃! i, x ∈ D i) :
    ∑ i, stack (D i) 1 x = stack A 1 x := by
  by_cases hx : x ∈ A
  · obtain ⟨i, hi, he⟩ := hu hx
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => ?_)]
    · simp [stack, hx, hi]
    · simp [stack, show x ∉ D j from fun h => hj (he _ h)]
  · simp [stack, hx, show ∀ i, x ∉ D i from fun i h => hx (hs i h)]

theorem WordPieces.trans (h : G.WordPieces p q) (h' : G.WordPieces q r) : G.WordPieces p r := by
  obtain ⟨J, _, A, e, ha, hp, hq⟩ := h
  obtain ⟨K, _, C, f, hc, hq', hr⟩ := h'
  let B (i : J) := e i '' A i
  have hb (i : J) : IsClopen (B i) := clopen_move (ha i).1 _
  let D (i : J) (j : K) := A i ∩ e i ⁻¹' (C j ∩ {y | number B i y = number C j y})
  have hd (i : J) (j : K) : IsClopen (D i j) := by
    have he : IsLocallyConstant (fun y => number B i y = number C j y) :=
      (number_lc B hb i).comp₂ (number_lc C (fun j => (hc j).1) j) (· = ·)
    refine (ha i).1.inter (((hc j).1.inter ?_).preimage (e i).continuous)
    simpa using he.isClopen_fiber True
  let E (i : J) (j : K) := (e i).trans (f j) '' D i j
  have memE (i : J) (j : K) (z : V) :
      z ∈ E i j ↔ z ∈ f j '' C j ∧ (f j).symm z ∈ B i ∧
        number B i ((f j).symm z) = number C j ((f j).symm z) := by
    constructor
    · rintro ⟨x, ⟨hx, hy, he⟩, rfl⟩
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      exact ⟨⟨_, hy, rfl⟩, ⟨x, hx, rfl⟩, he⟩
    · rintro ⟨⟨y, hy, rfl⟩, hb, he⟩
      rw [Homeomorph.symm_apply_apply] at hb he
      obtain ⟨x, hx, rfl⟩ := hb
      exact ⟨x, ⟨hx, hy, he⟩, rfl⟩
  refine ⟨J × K, inferInstance, fun ij => D ij.1 ij.2, fun ij => (e ij.1).trans (f ij.2),
    fun ⟨i, j⟩ => ⟨hd i j, ((ha i).2.restrict Set.inter_subset_left).trans
      ((hc j).2.restrict ?_)⟩, ?_, ?_⟩
  · exact Set.image_subset_iff.mpr fun x hx => hx.2.1
  · intro x
    rw [Fintype.sum_prod_type, ← hp]
    refine sum_congr rfl fun i _ => count_split (D i) x (A i) (fun _ h => h.1) ?_
    intro hx
    have hn := (number_props B (e i x) 0).1 i ⟨x, hx, rfl⟩
    change number B i (e i x) < ∑ j, stack (e j '' A j) 1 (e i x) at hn
    rw [hq, ← hq'] at hn
    obtain ⟨j, ⟨hj, he⟩, hu⟩ := (number_props C (e i x) _).2 hn
    exact ⟨j, ⟨hx, hj, he.symm⟩, fun j' hj' => hu j' ⟨hj'.2.1, hj'.2.2.symm⟩⟩
  · intro z
    rw [Fintype.sum_prod_type, sum_comm, ← hr]
    refine sum_congr rfl fun j _ => count_split (fun i => E i j) z _ (fun i h =>
      ((memE i j z).mp h).1) ?_
    rintro ⟨y, hy, rfl⟩
    have hn := (number_props C y 0).1 j hy
    rw [hq', ← hq] at hn
    obtain ⟨i, hi, hu⟩ := (number_props B y _).2 hn
    simp only [memE, Homeomorph.symm_apply_apply]
    exact ⟨i, ⟨⟨_, hy, rfl⟩, hi⟩, fun i' hi' => hu _ hi'.2⟩

theorem WordPieces.symm (h : G.WordPieces p q) : G.WordPieces q p := by
  obtain ⟨J, _, A, e, ha, hp, hq⟩ := h
  refine ⟨J, inferInstance, fun i => e i '' A i, fun i => (e i).symm,
    fun i => ⟨clopen_move (ha i).1 _, (ha i).2.symm⟩, hq, fun x => ?_⟩
  simpa only [back_image] using hp x

theorem WordPieces.add (h : G.WordPieces p q) (h' : G.WordPieces r s) :
    G.WordPieces (p+r) (q+s) := by
  obtain ⟨J, _, A, e, ha, hp, hq⟩ := h
  obtain ⟨K, _, B, f, hb, hr, hs⟩ := h'
  refine ⟨J ⊕ K, inferInstance, Sum.elim A B, Sum.elim e f, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact ha i
    · exact hb j
  · intro x
    exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (hp x) (hr x))
  · intro x
    exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (hq x) (hs x))

private theorem levels {m n : ℕ} (h : n ≤ m) :
    ∑ i : Fin m, (if i.val < n then 1 else 0 : ℕ) = n := by
  have he : ((range m).filter fun i => i < n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then 1 else 0 : ℕ → ℕ), sum_boole, he]
  simp

variable [CompactSpace V]

theorem WordPieces.refl (G : Graph V I) (hp : IsLocallyConstant p) : G.WordPieces p p := by
  obtain ⟨m, hm⟩ := hp.range_finite.bddAbove
  let J := ULift.{u} (Fin m)
  let A := fun i : J => {x | i.down.val < p x}
  have he (x : V) : ∑ i, stack (A i) 1 x = p x := by
    rw [← Equiv.ulift.symm.sum_comp]
    simpa [A, stack] using levels (hm (Set.mem_range_self x))
  refine ⟨J, inferInstance, A, fun _ => Homeomorph.refl V, fun i => ⟨?_, .nil _⟩, he, ?_⟩
  · simpa [A] using (hp.comp fun n => i.down.val < n).isClopen_fiber True
  · simpa using he

variable [Fintype I]

theorem WordPieces.edge {w : V → I → ℕ} (hw : G.Valid w) (hl : IsLocallyConstant w) :
    G.WordPieces (fun x => if x ∈ G.left then ∑ i, w x i else 0)
      (fun x => if x ∈ G.left then 0 else ∑ i, w x i) := by
  obtain ⟨m, hm⟩ := (hl.comp fun v => ∑ i, v i).range_finite.bddAbove
  have hb (x : V) (i : I) : w x i ≤ m :=
    (single_le_sum (f := w x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hm (Set.mem_range_self x))
  let A := fun i (a : Fin m) => G.left ∩ {x | a.val < w x i}
  have hs (i : I) (a : Fin m) : A i a ⊆ G.active i ∩ G.left := by
    intro x hx
    refine ⟨?_, hx.1⟩
    by_contra hn
    exact (Nat.not_lt_zero a.val) ((hw.off x i hn) ▸ (show a.val < w x i from hx.2))
  have ht (i : I) (a : Fin m) : G.turn i '' A i a = G.leftᶜ ∩ {x | a.val < w x i} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := (hs i a hy).1
      exact ⟨fun h' => (G.changes i y h).mp h' hy.1,
        show a.val < w (G.turn i y) i by rw [hw.symm _ _ h]; exact hy.2⟩
    · rintro ⟨hx, ha⟩
      change a.val < w x i at ha
      have h : x ∈ G.active i := by
        by_contra hn
        rw [hw.off _ _ hn] at ha
        omega
      exact ⟨_, ⟨(G.changes i x h).mpr hx, show a.val < w (G.turn i x) i by
        rw [hw.symm _ _ h]; exact ha⟩, G.invol i x⟩
  refine ⟨I × Fin m, inferInstance, fun p => A p.1 p.2, fun p => G.turn p.1,
    fun ⟨i,a⟩ => ⟨G.left_clopen.inter ?_, .forward (hs i a)⟩, ?_, ?_⟩
  · simpa using (hl.comp fun v => a.val < v i).isClopen_fiber True
  · intro x
    rw [Fintype.sum_prod_type]
    by_cases hx : x ∈ G.left
    · simp only [ite_eq_left hx]
      exact sum_congr rfl fun i _ => by simpa [stack, A, hx] using levels (hb x i)
    · simp [stack, A, hx]
  · intro x
    rw [Fintype.sum_prod_type]
    simp only [ht]
    by_cases hx : x ∈ G.left
    · simp [stack, hx]
    · rw [ite_eq_right hx]
      exact sum_congr rfl fun i _ => by simpa [stack, hx] using levels (hb x i)

/-- Compactness bounds the heights of all intermediate stacks. -/
theorem Route.wordPieces (h : G.Route p q) : G.WordPieces p q := by
  induction h with
  | refl hp => exact WordPieces.refl G hp
  | edge hw hl => exact WordPieces.edge hw hl
  | symm _ h => exact h.symm
  | trans _ _ h g => exact h.trans g
  | add _ _ h g => exact h.add g

theorem route_iff_wordPieces : G.Route p q ↔ G.WordPieces p q :=
  ⟨Route.wordPieces, WordPieces.route⟩

theorem mem_wordSpectrum_iff_wordPieces (k : ℕ) :
    k ∈ G.wordSpectrum ↔ G.WordPieces (stack G.left k) (stack G.leftᶜ k) :=
  route_iff_wordPieces

/-- A family of words with specified source and target copies, as in §1.1.
On copy `a` the domains over all `(i,b)` cover the left side exactly once
and nothing else. On copy `b` the images over all `(i,a)` do the same on
the right. Thus the word homeomorphisms restrict to a bijection. -/
def CopiedWords (G : Graph V I) (k : ℕ) : Prop :=
  ∃ (J : Type u) (_ : Fintype J) (U : J → Fin k → Fin k → Set V) (e : J → V ≃ₜ V),
    (∀ i a b, IsClopen (U i a b) ∧ G.WordPath (U i a b) (e i)) ∧
    (∀ x a, ∑ t : J × Fin k, stack (U t.1 a t.2) 1 x = stack G.left 1 x) ∧
    (∀ y b, ∑ t : J × Fin k, stack (e t.1 '' U t.1 t.2 b) 1 y = stack G.leftᶜ 1 y)

variable {k : ℕ}

omit [CompactSpace V] [Fintype I] in
theorem CopiedWords.forget (h : G.CopiedWords k) :
    G.WordPieces (stack G.left k) (stack G.leftᶜ k) := by
  obtain ⟨J, _, U, e, hc, hl, hr⟩ := h
  refine ⟨Fin k × (J × Fin k), inferInstance, fun t => U t.2.1 t.1 t.2.2,
    fun t => e t.2.1, fun t => hc _ _ _, ?_, ?_⟩
  · intro x
    rw [Fintype.sum_prod_type]
    change ∑ a, ∑ t : J × Fin k, stack (U t.1 a t.2) 1 x = _
    simp_rw [hl]
    by_cases hx : x ∈ G.left <;> simp [stack, hx]
  · intro y
    rw [Fintype.sum_prod_type]
    have reorder (g : Fin k → J → Fin k → ℕ) :
        (∑ a, ∑ t : J × Fin k, g a t.1 t.2) = ∑ b, ∑ t : J × Fin k, g t.2 t.1 b := by
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
      simp_rw [show ∀ i, (∑ a, ∑ b, g a i b) = (∑ b, ∑ a, g a i b) from fun i => sum_comm]
      rw [sum_comm]
    rw [reorder (fun a i b => stack (e i '' U i a b) 1 y)]
    simp_rw [hr]
    by_cases hy : y ∈ G.left <;> simp [stack, hy]

omit [CompactSpace V] [Fintype I] in
theorem WordPieces.copies (h : G.WordPieces (stack G.left k) (stack G.leftᶜ k)) :
    G.CopiedWords k := by
  obtain ⟨J, _, A, e, ha, hp, hq⟩ := h
  let B (i : J) := e i '' A i
  have hb (i : J) : IsClopen (B i) := clopen_move (ha i).1 _
  let U (i : J) (a b : Fin k) := A i ∩ {x | number A i x = a.val} ∩
    (e i ⁻¹' {y | number B i y = b.val})
  have left (i : J) (x : V) (hx : x ∈ A i) : x ∈ G.left ∧ number A i x < k := by
    have h := (number_props A x 0).1 i hx
    rw [hp] at h
    unfold stack at h
    split at h
    · exact ⟨by assumption, h⟩
    · omega
  have right (i : J) (y : V) (hy : y ∈ B i) : y ∈ G.leftᶜ ∧ number B i y < k := by
    have h := (number_props B y 0).1 i hy
    change number B i y < ∑ j, stack (e j '' A j) 1 y at h
    rw [hq] at h
    unfold stack at h
    split at h
    · exact ⟨by assumption, h⟩
    · omega
  refine ⟨J, inferInstance, U, e, fun i a b => ⟨?_, (ha i).2.restrict
    (fun _ h => h.1.1)⟩, ?_, ?_⟩
  · exact ((ha i).1.inter ((number_lc A (fun i => (ha i).1) i).isClopen_fiber _)).inter
      (((number_lc B hb i).isClopen_fiber _).preimage (e i).continuous)
  · intro x a
    apply count_split
    · exact fun t ht => (left t.1 x ht.1.1).1
    intro hx
    have hn : a.val < ∑ i, stack (A i) 1 x := by rw [hp]; simp [stack, hx]
    obtain ⟨i, ⟨hi, he⟩, hu⟩ := (number_props A x a.val).2 hn
    let b : Fin k := ⟨_, (right i (e i x) ⟨x, hi, rfl⟩).2⟩
    refine ⟨(i, b), ⟨⟨hi, he⟩, rfl⟩, ?_⟩
    rintro ⟨j, c⟩ ⟨⟨hj, hj'⟩, hc⟩
    have hji := hu j ⟨hj, hj'⟩
    subst j
    exact Prod.ext rfl (Fin.ext (Eq.symm hc))
  · intro y b
    apply count_split
    · rintro ⟨i, a⟩ ⟨x, hx, rfl⟩
      exact (right i _ ⟨x, hx.1.1, rfl⟩).1
    intro hy
    have hn : b.val < ∑ i, stack (B i) 1 y := by
      change b.val < ∑ i, stack (e i '' A i) 1 y
      rw [hq]
      simp only [stack, ite_eq_left hy]
      exact b.isLt
    obtain ⟨i, ⟨⟨x, hx, rfl⟩, he⟩, hu⟩ := (number_props B y b.val).2 hn
    let a : Fin k := ⟨_, (left i x hx).2⟩
    refine ⟨(i, a), ⟨x, ⟨⟨hx, rfl⟩, he⟩, rfl⟩, ?_⟩
    rintro ⟨j, c⟩ ⟨z, ⟨⟨hz, hc⟩, he'⟩, heq⟩
    change e j z = e i x at heq
    change number B j (e j z) = b.val at he'
    rw [heq] at he'
    have hji := hu j ⟨⟨z, hz, heq⟩, he'⟩
    subst j
    obtain rfl := (e i).injective heq
    exact Prod.ext rfl (Fin.ext (Eq.symm hc))

/-- The route spectrum is exactly the clopen word spectrum on the copied sides. -/
theorem mem_wordSpectrum_iff_copiedWords (k : ℕ) :
    k ∈ G.wordSpectrum ↔ G.CopiedWords k :=
  (mem_wordSpectrum_iff_wordPieces k).trans ⟨WordPieces.copies, CopiedWords.forget⟩

omit [TopologicalSpace V] [CompactSpace V] in
private theorem partition_info {J : Type*} [Fintype J] {S : Set V} {U : J → Set V}
    (h : ∀ x, ∑ i, stack (U i) 1 x = stack S 1 x) :
    (∀ i, U i ⊆ S) ∧ (∀ x ∈ S, ∃! i, x ∈ U i) := by
  constructor
  · intro i x hx
    have hl := single_le_sum (f := fun j => stack (U j) 1 x)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [h] at hl
    by_contra hn
    simp [stack, hx, hn] at hl
  · intro x hx
    have hc : (univ.filter fun i => x ∈ U i).card = 1 := by
      simpa [stack, hx, sum_boole] using h x
    obtain ⟨i, he⟩ := card_eq_one.mp hc
    have hm (j : J) : x ∈ U j ↔ j = i := by
      simpa using (show j ∈ univ.filter (fun j => x ∈ U j) ↔ j ∈ ({i} : Finset J) by rw [he])
    exact ⟨i, (hm i).mpr rfl, fun j hj => (hm j).mp hj⟩

omit [CompactSpace V] [Fintype I] in
/-- Extract an actual bijection of the copied sides and a finite family of
clopen word pieces on which its vertex and copy coordinates are prescribed. -/
theorem CopiedWords.bijection (h : G.CopiedWords k) :
    ∃ (F : (↥G.left × Fin k) ≃ (↥(G.leftᶜ) × Fin k)) (J : Type u) (_ : Fintype J)
      (U : J → Fin k → Fin k → Set V) (e : J → V ≃ₜ V),
      (∀ i a b, IsClopen (U i a b) ∧ G.WordPath (U i a b) (e i)) ∧
      (∀ x : G.left, ∀ a, ∃ i b, x.val ∈ U i a b) ∧
      ∀ (x : G.left) a i b, x.val ∈ U i a b →
        (F (x, a)).1.val = e i x.val ∧ (F (x, a)).2 = b := by
  obtain ⟨J, _, U, e, hc, hl, hr⟩ := h
  have ls (a : Fin k) := partition_info (U := fun t : J × Fin k => U t.1 a t.2)
    (fun x => hl x a)
  have rs (b : Fin k) := partition_info (U := fun t : J × Fin k => e t.1 '' U t.1 t.2 b)
    (fun y => hr y b)
  let t := fun x : G.left => fun a => ((ls a).2 _ x.property).choose
  have ht (x : G.left) (a) : x.val ∈ U (t x a).1 a (t x a).2 :=
    ((ls a).2 _ x.property).choose_spec.1
  let F : (↥G.left × Fin k) → (↥(G.leftᶜ) × Fin k) := fun ⟨x,a⟩ =>
    (⟨e (t x a).1 x.val, (rs (t x a).2).1 ((t x a).1, a) ⟨_, ht x a, rfl⟩⟩, (t x a).2)
  have act (x : G.left) (a i b) (h : x.val ∈ U i a b) :
      (F (x, a)).1.val = e i x.val ∧ (F (x, a)).2 = b := by
    have he : t x a = (i, b) := ((ls a).2 _ x.property).unique (ht x a) h
    simp [F, he]
  have inj : Function.Injective F := by
    rintro ⟨x, a⟩ ⟨z, c⟩ he
    have he1 : e (t x a).1 x.val = e (t z c).1 z.val :=
      congrArg (fun u => u.1.val) he
    have he2 : (t x a).2 = (t z c).2 := congrArg (fun u : ↥(G.leftᶜ) × Fin k => u.2) he
    have hu := (rs (t z c).2).2 _ (F (z,c)).1.property
    have hx := ht x a
    rw [he2] at hx
    have heq : ((t x a).1, a) = ((t z c).1, c) :=
      hu.unique ⟨x.val, hx, he1⟩ ⟨z.val, ht z c, rfl⟩
    rw [(Prod.mk.inj heq).1] at he1
    exact Prod.ext (Subtype.ext ((e _).injective he1)) (Prod.mk.inj heq).2
  have surj : Function.Surjective F := by
    rintro ⟨y, b⟩
    obtain ⟨⟨i,a⟩, ⟨x, hx, he⟩, _⟩ := (rs b).2 _ y.property
    let z : G.left := ⟨x, (ls a).1 (i,b) hx⟩
    obtain ⟨he', hb⟩ := act z a i b hx
    exact ⟨(z,a), Prod.ext (Subtype.ext (he'.trans he)) hb⟩
  exact ⟨Equiv.ofBijective F ⟨inj, surj⟩, J, inferInstance, U, e, hc,
    fun x a => ⟨_, _, ht x a⟩, act⟩

end Paper2.Graph
