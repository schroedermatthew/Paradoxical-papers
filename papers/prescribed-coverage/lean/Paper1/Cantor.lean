import Paper1.Basic
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Paper 1: Cantor spaces (Section 9.1)

A Cantor space is a nonempty compact metrizable zero-dimensional space without isolated points. The
paper uses that all such spaces are homeomorphic. This is not in Mathlib and is proved here:
`nonempty_homeomorph`. The version `exists_homeomorph_of_labels` prescribes the images of the atoms of a
finite clopen partition.
-/

namespace Paper1

open Topology TopologicalSpace

/-- **Cantor spaces** (Section 9.1). -/
class IsCantor (X : Type*) [TopologicalSpace X] : Prop where
  nonempty : Nonempty X
  compact : CompactSpace X
  metrizable : MetrizableSpace X
  zeroDimensional : ZeroDimensionalSpace X
  not_isOpen_singleton : ∀ x : X, ¬IsOpen ({x} : Set X)

attribute [instance] IsCantor.nonempty IsCantor.compact IsCantor.metrizable
  IsCantor.zeroDimensional

/-! ### A binary tree of clopen sets -/

section Tree

variable {X : Type*} [TopologicalSpace X] [IsCantor X]

/-- A nonempty clopen set `C` is split into two nonempty parts by some clopen set `B`. If `U` splits `C`,
then `B = U`. -/
theorem exists_split {C U : Set X} (hC : IsClopen C) (hne : C.Nonempty) (hU : IsClopen U) :
    ∃ B : Set X, IsClopen B ∧ (C ∩ B).Nonempty ∧ (C \ B).Nonempty ∧
      ((C ∩ U = ∅ ∨ C ⊆ U) ∨ B = U) := by
  by_cases h : (C ∩ U).Nonempty ∧ (C \ U).Nonempty
  · exact ⟨U, hU, h.1, h.2, Or.inr rfl⟩
  have h1 : C ∩ U = ∅ ∨ C ⊆ U := by
    rcases not_and_or.1 h with h | h
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 h)
    · exact Or.inr (Set.diff_eq_empty.1 (Set.not_nonempty_iff_eq_empty.1 h))
  -- `C` has two points
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ C, x ≠ y := by
    by_contra h2
    push Not at h2
    refine IsCantor.not_isOpen_singleton x ?_
    have e : C = {x} := Set.Subset.antisymm (fun y hy => (h2 y hy).symm)
      (Set.singleton_subset_iff.2 hx)
    rw [← e]
    exact hC.2
  obtain ⟨B, hB, hxB, hyB⟩ := exists_isClopen_of_totally_separated hxy
  exact ⟨B, hB, ⟨x, hx, hxB⟩, ⟨y, hy, hyB⟩, Or.inl h1⟩

open Classical in
/-- A clopen set that splits `C`, equal to `U` if possible. -/
noncomputable def split (C U : Set X) : Set X :=
  if h : IsClopen C ∧ C.Nonempty ∧ IsClopen U then (exists_split h.1 h.2.1 h.2.2).choose else ∅

theorem isClopen_split (C U : Set X) : IsClopen (split C U) := by
  unfold split
  split_ifs with h
  · exact (exists_split h.1 h.2.1 h.2.2).choose_spec.1
  · exact isClopen_empty

theorem split_spec {C U : Set X} (hC : IsClopen C) (hne : C.Nonempty) (hU : IsClopen U) :
    (C ∩ split C U).Nonempty ∧ (C \ split C U).Nonempty ∧
      ((C ∩ U = ∅ ∨ C ⊆ U) ∨ split C U = U) := by
  have h : IsClopen C ∧ C.Nonempty ∧ IsClopen U := ⟨hC, hne, hU⟩
  unfold split
  rw [dif_pos h]
  exact (exists_split h.1 h.2.1 h.2.2).choose_spec.2

open Classical in
/-- The first `n` turns at `x`, the last one first. At stage `n` the cell of `x` is split by a clopen
set that agrees with `U n` on the cell, if `U n` splits it. -/
noncomputable def turns (U : ℕ → Set X) : ℕ → X → List Bool
  | 0 => fun _ => []
  | n + 1 => fun x => decide (x ∈ split {y | turns U n y = turns U n x} (U n)) :: turns U n x

theorem turns_succ_eq {U : ℕ → Set X} {n : ℕ} {x : X} {a : Bool} {l : List Bool} :
    turns U (n + 1) x = a :: l ↔
      turns U n x = l ∧ (x ∈ split {y | turns U n y = l} (U n) ↔ a = true) := by
  classical
  change decide (x ∈ split {y | turns U n y = turns U n x} (U n)) :: turns U n x = a :: l ↔ _
  rw [List.cons.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨rfl, by rw [← h1, decide_eq_true_iff]⟩
  · rintro ⟨rfl, h⟩
    refine ⟨?_, rfl⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact h

theorem length_turns (U : ℕ → Set X) (n : ℕ) (x : X) : (turns U n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

variable {U : ℕ → Set X}

theorem isClopen_cell (n : ℕ) (l : List Bool) : IsClopen {x | turns U n x = l} := by
  induction n generalizing l with
  | zero =>
    by_cases h : ([] : List Bool) = l
    · have e : {x : X | turns U 0 x = l} = Set.univ := Set.eq_univ_of_forall fun _ => h
      rw [e]
      exact isClopen_univ
    · have e : {x : X | turns U 0 x = l} = ∅ := Set.eq_empty_of_forall_notMem fun _ h' => h h'
      rw [e]
      exact isClopen_empty
  | succ n ih =>
    cases l with
    | nil =>
      have e : {x : X | turns U (n + 1) x = []} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x h => List.cons_ne_nil _ _ h
      rw [e]
      exact isClopen_empty
    | cons a l =>
      have e : {x : X | turns U (n + 1) x = a :: l} = {x | turns U n x = l} ∩
          {x | x ∈ split {y | turns U n y = l} (U n) ↔ a = true} := Set.ext fun x => turns_succ_eq
      rw [e]
      refine (ih l).inter ?_
      cases a
      · have e' : {x : X | x ∈ split {y | turns U n y = l} (U n) ↔ false = true} =
            (split {y | turns U n y = l} (U n))ᶜ := Set.ext fun x => by simp
        rw [e']
        exact (isClopen_split _ _).compl
      · have e' : {x : X | x ∈ split {y | turns U n y = l} (U n) ↔ true = true} =
            split {y | turns U n y = l} (U n) := Set.ext fun x => by simp
        rw [e']
        exact isClopen_split _ _

/-- Every sequence of turns occurs. -/
theorem exists_turns (hU : ∀ n, IsClopen (U n)) (n : ℕ) (l : List Bool) (hl : l.length = n) :
    ∃ x : X, turns U n x = l := by
  induction n generalizing l with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨x, (List.length_eq_zero_iff.1 hl).symm⟩
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      obtain ⟨x, hx⟩ := ih l (Nat.succ.inj hl)
      obtain ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩, _⟩ :=
        split_spec (isClopen_cell (U := U) n l) ⟨x, hx⟩ (hU n)
      cases a
      · exact ⟨z, turns_succ_eq.2 ⟨hz, iff_of_false hz' Bool.false_ne_true⟩⟩
      · exact ⟨y, turns_succ_eq.2 ⟨hy, iff_of_true hy' rfl⟩⟩

/-- After stage `n` the cells are not split by `U n` any more. -/
theorem mem_iff_of_turns (hU : ∀ n, IsClopen (U n)) {n : ℕ} {x y : X}
    (h : turns U (n + 1) x = turns U (n + 1) y) : x ∈ U n ↔ y ∈ U n := by
  obtain ⟨h1, h2⟩ := turns_succ_eq.1 h
  have hy : y ∈ {z | turns U n z = turns U n y} := rfl
  have h3 := (turns_succ_eq (U := U) (n := n) (x := y) (a := _) (l := turns U n y)).1 rfl
  obtain ⟨_, _, h4⟩ := split_spec (isClopen_cell (U := U) n (turns U n y)) ⟨y, hy⟩ (hU n)
  rcases h4 with (h4 | h4) | h4
  · refine iff_of_false (fun h5 => ?_) fun h5 => ?_
    · exact Set.eq_empty_iff_forall_notMem.1 h4 x ⟨h1, h5⟩
    · exact Set.eq_empty_iff_forall_notMem.1 h4 y ⟨hy, h5⟩
  · exact iff_of_true (h4 h1) (h4 hy)
  · rw [← h4]
    exact h2.trans h3.2.symm

/-- **A Cantor space is homeomorphic to `{0,1}^ℕ`.** Let `U n` be a list of all clopen sets. A point is
sent to the sequence of its turns. This map is continuous. Two points are separated by some `U n`, so
they have different turns. Every sequence occurs by compactness. -/
theorem nonempty_homeomorph_nat_bool (X : Type*) [TopologicalSpace X] [IsCantor X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  classical
  haveI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨V, hV⟩ := exists_surjective_nat (Clopens X)
  let U : ℕ → Set X := fun n => V n
  have hU : ∀ n, IsClopen (U n) := fun n => (V n).isClopen
  let f : X → ℕ → Bool := fun x n => (turns U (n + 1) x).headI
  have hsucc : ∀ n x, turns U (n + 1) x = f x n :: turns U n x := fun n x => rfl
  have hcont : Continuous f := by
    refine continuous_pi fun n => ?_
    have h1 : IsLocallyConstant (turns U (n + 1)) := by
      intro s
      have e : turns U (n + 1) ⁻¹' s = ⋃ l ∈ s, {x | turns U (n + 1) x = l} := by
        ext x
        simp
      rw [e]
      exact isOpen_biUnion fun l _ => (isClopen_cell (n + 1) l).2
    exact (h1.comp List.headI).continuous
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : ∀ n, turns U n x = turns U n y := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [hsucc, hsucc, ih, hxy]
    by_contra hne
    obtain ⟨W, hW, hxW, hyW⟩ := exists_isClopen_of_totally_separated hne
    obtain ⟨n, hn⟩ := hV ⟨W, hW⟩
    have h2 := mem_iff_of_turns hU (h1 (n + 1))
    have h3 : U n = W := congrArg (fun W : Clopens X => (W : Set X)) hn
    rw [h3] at h2
    exact hyW (h2.1 hxW)
  have hsurj : Function.Surjective f := by
    intro b
    let l : ℕ → List Bool := fun n => Nat.rec [] (fun n l => b n :: l) n
    have hl : ∀ n, (l n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (· + 1) ih
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {x : X | turns U n x = l n}) (fun n x hx => (turns_succ_eq.1 hx).1)
      (fun n => exists_turns hU n (l n) (hl n)) (isClopen_cell 0 _).1.isCompact
      fun n => (isClopen_cell n _).1
    refine ⟨x, funext fun n => ?_⟩
    have h1 : turns U (n + 1) x = b n :: l n := Set.mem_iInter.1 hx (n + 1)
    change (turns U (n + 1) x).headI = b n
    rw [h1]
    rfl
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont⟩

end Tree

/-! ### Homeomorphisms between Cantor spaces -/

/-- **All Cantor spaces are homeomorphic.** -/
theorem nonempty_homeomorph (X Y : Type*) [TopologicalSpace X] [IsCantor X] [TopologicalSpace Y]
    [IsCantor Y] : Nonempty (X ≃ₜ Y) := by
  obtain ⟨e⟩ := nonempty_homeomorph_nat_bool X
  obtain ⟨e'⟩ := nonempty_homeomorph_nat_bool Y
  exact ⟨e.trans e'.symm⟩

/-- **A nonempty clopen subset of a Cantor space is a Cantor space.** -/
theorem isCantor_of_isClopen {X : Type*} [TopologicalSpace X] [IsCantor X] {E : Set X}
    (hE : IsClopen E) (hne : E.Nonempty) : IsCantor E where
  nonempty := hne.to_subtype
  compact := isCompact_iff_compactSpace.1 hE.1.isCompact
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton x hx := by
    refine IsCantor.not_isOpen_singleton (x : X) ?_
    have h := hE.2.isOpenMap_subtype_val _ hx
    rwa [Set.image_singleton] at h

/-- **Pasting homeomorphisms** (proof of Theorem 9.1). Two Cantor spaces are labelled continuously by the
same finite set, or by any discrete set, and the same labels occur. Then some homeomorphism between them
preserves the labels. -/
theorem exists_homeomorph_of_labels {X Y L : Type*} [TopologicalSpace X] [IsCantor X]
    [TopologicalSpace Y] [IsCantor Y] {p : X → L} {q : Y → L} (hp : IsLocallyConstant p)
    (hq : IsLocallyConstant q) (hr : Set.range q = Set.range p) :
    ∃ b : Y ≃ₜ X, ∀ y, p (b y) = q y := by
  classical
  have h1 : ∀ l, Nonempty ({y | q y = l} ≃ₜ {x | p x = l}) := by
    intro l
    have hpl : IsClopen {x | p x = l} := ⟨hp.isClosed_fiber l, hp.isOpen_fiber l⟩
    have hql : IsClopen {y | q y = l} := ⟨hq.isClosed_fiber l, hq.isOpen_fiber l⟩
    by_cases hl : l ∈ Set.range p
    · haveI := isCantor_of_isClopen hpl hl
      haveI := isCantor_of_isClopen hql (by rwa [← hr] at hl)
      exact nonempty_homeomorph _ _
    · haveI : IsEmpty {x | p x = l} := ⟨fun x => hl ⟨x, x.2⟩⟩
      haveI : IsEmpty {y | q y = l} := ⟨fun y => hl (by rw [← hr]; exact ⟨y, y.2⟩)⟩
      exact ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
               continuous_toFun := continuous_of_const fun x => isEmptyElim x
               continuous_invFun := continuous_of_const fun x => isEmptyElim x }⟩
  let e : ∀ l, {y | q y = l} ≃ₜ {x | p x = l} := fun l => (h1 l).some
  let b : Y → X := fun y => e (q y) ⟨y, rfl⟩
  let c : X → Y := fun x => (e (p x)).symm ⟨x, rfl⟩
  have hb : ∀ l y (h : q y = l), b y = e l ⟨y, h⟩ := by
    rintro _ y rfl
    rfl
  have hc : ∀ l x (h : p x = l), c x = (e l).symm ⟨x, h⟩ := by
    rintro _ x rfl
    rfl
  have hpb : ∀ y, p (b y) = q y := fun y => (e (q y) ⟨y, rfl⟩).2
  have hqc : ∀ x, q (c x) = p x := fun x => ((e (p x)).symm ⟨x, rfl⟩).2
  have hcb : ∀ y, c (b y) = y := by
    intro y
    rw [hc (q y) (b y) (hpb y)]
    exact congrArg Subtype.val ((e (q y)).symm_apply_apply ⟨y, rfl⟩)
  have hbc : ∀ x, b (c x) = x := by
    intro x
    rw [hb (p x) (c x) (hqc x)]
    exact congrArg Subtype.val ((e (p x)).apply_symm_apply ⟨x, rfl⟩)
  have hbcont : Continuous b := by
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    have h2 : ContinuousOn b {y | q y = q y₀} := by
      rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp (e (q y₀)).continuous).congr fun y =>
        (hb (q y₀) y y.2).symm
    exact h2.continuousAt ((hq.isOpen_fiber _).mem_nhds rfl)
  have hccont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have h2 : ContinuousOn c {x | p x = p x₀} := by
      rw [continuousOn_iff_continuous_restrict]
      exact (continuous_subtype_val.comp (e (p x₀)).symm.continuous).congr fun x =>
        (hc (p x₀) x x.2).symm
    exact h2.continuousAt ((hp.isOpen_fiber _).mem_nhds rfl)
  exact ⟨⟨⟨b, c, hcb, hbc⟩, hbcont, hccont⟩, hpb⟩

/-! ### Examples of Cantor spaces -/

/-- The space `{0,1}^ℕ` is a Cantor space. -/
instance : IsCantor (ℕ → Bool) where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton x hx := by
    obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hx x rfl
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
    have h3 : Function.update x n (!x n) ∈ ({x} : Set (ℕ → Bool)) := by
      refine h2 fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hn (Finset.mem_coe.1 hi))]
      exact (h1 i (Finset.mem_coe.1 hi)).2
    have h4 := congrFun (Set.mem_singleton_iff.1 h3) n
    rw [Function.update_self] at h4
    exact Bool.not_ne_self _ h4

end Paper1
