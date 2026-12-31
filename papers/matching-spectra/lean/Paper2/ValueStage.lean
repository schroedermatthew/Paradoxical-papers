import Mathlib.Algebra.Module.NatInt
import Mathlib.Topology.Clopen
import Paper2.Refinement

/-!
Finite weighted clopen partitions in §10.1. A stage may retain empty
pieces for indexing purposes. Exactly these pieces have value zero.
-/

noncomputable section
open Classical

namespace Paper2.ValueStage

structure Stage (X Q : Type) [TopologicalSpace X] [AddCommMonoid Q] where
  I : Type
  [finite : Fintype I]
  cell : I → Set X
  clopen : ∀ i, IsClopen (cell i)
  disj : Pairwise fun i j => Disjoint (cell i) (cell j)
  cover : ⋃ i, cell i = Set.univ
  weight : I → Q
  nonempty_iff : ∀ i, (cell i).Nonempty ↔ weight i ≠ 0

attribute [instance] Stage.finite

end Paper2.ValueStage

namespace Paper2.ValueStage.Stage

variable {X Q : Type} [TopologicalSpace X] [AddCommMonoid Q]
  {U V D : Set X} (s : Stage X Q)

def Covers (U : Set X) : Prop :=
  ∀ i, s.cell i ⊆ U ∨ Disjoint (s.cell i) U

def val (U : Set X) : Q := ∑ i, if s.cell i ⊆ U then s.weight i else 0

def Extends (t s : Stage X Q) : Prop :=
  ∀ U, s.Covers U → t.Covers U ∧ t.val U = s.val U

theorem covers_empty : s.Covers ∅ := fun _ => Or.inr (by simp)

theorem covers_univ : s.Covers Set.univ := fun _ => Or.inl (Set.subset_univ _)

theorem covers_union (hu : s.Covers U) (hv : s.Covers V) : s.Covers (U ∪ V) := by
  intro i
  rcases hu i with hi | hi
  · exact Or.inl (hi.trans Set.subset_union_left)
  rcases hv i with hj | hj
  · exact Or.inl (hj.trans Set.subset_union_right)
  exact Or.inr (Set.disjoint_union_right.mpr ⟨hi,hj⟩)

theorem covers_inter (hu : s.Covers U) (hv : s.Covers V) : s.Covers (U ∩ V) := by
  intro i
  rcases hu i with hi | hi
  · rcases hv i with hj | hj
    · exact Or.inl (Set.subset_inter hi hj)
    · exact Or.inr (hj.mono_right Set.inter_subset_right)
  · exact Or.inr (hi.mono_right Set.inter_subset_left)

theorem covers_diff (hu : s.Covers U) (hv : s.Covers V) : s.Covers (U \ V) := by
  intro i
  rcases hu i with hi | hi
  · rcases hv i with hj | hj
    · exact Or.inr (Set.disjoint_left.mpr fun _ hx hy => hy.2 (hj hx))
    · exact Or.inl fun _ hx => ⟨hi hx, Set.disjoint_left.mp hj hx⟩
  · exact Or.inr (hi.mono_right Set.sdiff_subset)

omit [TopologicalSpace X] in
private theorem off_cell {C : Set X} {q : Q} (hc : C.Nonempty ↔ q ≠ 0)
    (hd : Disjoint C U) : (if C ⊆ U then q else 0) = 0 := by
  split
  · rename_i hs
    by_contra hq
    obtain ⟨x, hx⟩ := hc.mpr hq
    exact Set.disjoint_left.mp hd hx (hs hx)
  · rfl

@[simp] theorem val_empty : s.val ∅ = 0 := by
  exact Finset.sum_eq_zero fun i _ => off_cell (s.nonempty_iff i) (by simp)

theorem val_union (hu : s.Covers U) (hv : s.Covers V) (hd : Disjoint U V) :
    s.val (U ∪ V) = s.val U + s.val V := by
  unfold val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hu i with hi | hi
  · rw [off_cell (s.nonempty_iff i) (hd.mono_left hi),
      ite_eq_left hi, ite_eq_left (hi.trans Set.subset_union_left), add_zero]
  rw [off_cell (s.nonempty_iff i) hi, zero_add]
  rcases hv i with hj | hj
  · rw [ite_eq_left hj, ite_eq_left (hj.trans Set.subset_union_right)]
  · rw [off_cell (s.nonempty_iff i) hj,
      off_cell (s.nonempty_iff i) (Set.disjoint_union_right.mpr ⟨hi,hj⟩)]

theorem detects (hzero : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0)
    (hu : s.Covers U) (hne : U.Nonempty) : s.val U ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, s.cell i by rw [s.cover]; trivial)
  have hs := (hu i).resolve_right (fun hd => Set.disjoint_left.mp hd hi hx)
  obtain ⟨r, hr⟩ := below_sum (fun j => if s.cell j ⊆ U then s.weight j else 0) i
  intro he
  have hh := (hzero _ _ (hr.trans he)).1
  exact (s.nonempty_iff i).mp ⟨x,hi⟩ (by simpa [hs] using hh)

def single (X : Type) [TopologicalSpace X] [Nonempty X] (q : Q) (hq : q ≠ 0) :
    Stage X Q where
  I := Unit
  cell _ := Set.univ
  clopen _ := isClopen_univ
  disj _ _ h := (h (Subsingleton.elim _ _)).elim
  cover := Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨(), Set.mem_univ _⟩
  weight _ := q
  nonempty_iff _ := iff_of_true Set.univ_nonempty hq

@[simp] theorem single_val_univ (X : Type) [TopologicalSpace X] [Nonempty X]
    (q : Q) (hq : q ≠ 0) : (single X q hq).val Set.univ = q := by
  change (∑ _ : Unit, if (Set.univ : Set X) ⊆ Set.univ then q else 0) = q
  simp

theorem extends_refl : s.Extends s := fun _ h => ⟨h,rfl⟩

theorem Extends.trans {r s t : Stage X Q} (h : t.Extends s) (g : s.Extends r) :
    t.Extends r := by
  intro U hu
  obtain ⟨hs, he⟩ := g U hu
  exact ⟨(h U hs).1, (h U hs).2.trans he⟩

/-- Inside every cell, make exactly the two pieces cut out by D.
Indexing by a product allows either of them to be empty. -/
private def cut (hd : IsClopen D) (a b : s.I → Q)
    (ha : ∀ i, (s.cell i ∩ D).Nonempty ↔ a i ≠ 0)
    (hb : ∀ i, (s.cell i \ D).Nonempty ↔ b i ≠ 0) : Stage X Q where
  I := s.I × Bool
  cell p := if p.2 then s.cell p.1 ∩ D else s.cell p.1 \ D
  clopen p := by
    split
    · exact (s.clopen _).inter hd
    · exact (s.clopen _).diff hd
  disj := by
    rintro ⟨i,c⟩ ⟨j,e⟩ hn
    by_cases h : i = j
    · subst j
      cases c <;> cases e <;> simp at hn ⊢
      · exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
      · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    · apply (s.disj h).mono
      · split
        · exact Set.inter_subset_left
        · exact Set.sdiff_subset
      · split
        · exact Set.inter_subset_left
        · exact Set.sdiff_subset
  cover := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, s.cell i by rw [s.cover]; trivial)
    by_cases hx : x ∈ D
    · exact Set.mem_iUnion.mpr ⟨(i,true), by simp [hi,hx]⟩
    · exact Set.mem_iUnion.mpr ⟨(i,false), by simp [hi,hx]⟩
  weight p := if p.2 then a p.1 else b p.1
  nonempty_iff p := by
    split
    · exact ha _
    · exact hb _

omit [TopologicalSpace X] in
private theorem cut_inside {P R : Set X} {q : Q}
    (hc : P ⊆ U ∨ Disjoint P U) (hr : R ⊆ P) (hne : R.Nonempty ↔ q ≠ 0)
    (hv : ∀ x ∈ R, x ∈ V ↔ x ∈ U) :
    (if R ⊆ V then q else 0) = if P ⊆ U then q else 0 := by
  by_cases hs : P ⊆ U
  · have h : R ⊆ V := fun x hx => (hv x hx).mpr (hs (hr hx))
    rw [ite_eq_left hs, ite_eq_left h]
  have hd := hc.resolve_left hs
  have h : Disjoint R V := Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp hd (hr hx) ((hv x hx).mp hy)
  rw [off_cell hne h, ite_eq_right hs]

/-- Refine all cells at once using an arbitrary clopen cut and prescribed
weights on its two sides. Values on resolved sets are unchanged. -/
theorem cut_exists (hd : IsClopen D) (a b : s.I → Q)
    (ha : ∀ i, (s.cell i ∩ D).Nonempty ↔ a i ≠ 0)
    (hb : ∀ i, (s.cell i \ D).Nonempty ↔ b i ≠ 0)
    (hab : ∀ i, a i + b i = s.weight i) :
    ∃ t : Stage X Q, t.Extends s ∧ t.Covers D ∧ ∀ U, s.Covers U →
      t.Covers (U ∩ D) ∧ t.Covers (U \ D) ∧
      t.val (U ∩ D) = (∑ i, if s.cell i ⊆ U then a i else 0) ∧
      t.val (U \ D) = (∑ i, if s.cell i ⊆ U then b i else 0) := by
  let t := s.cut hd a b ha hb
  have ht : t.Covers D := by
    rintro ⟨i, _ | _⟩
    · exact Or.inr (Set.disjoint_left.mpr fun _ hx hy => hx.2 hy)
    · exact Or.inl Set.inter_subset_right
  have hcov (U) (hu : s.Covers U) : t.Covers U := by
    intro p
    have hsub : t.cell p ⊆ s.cell p.1 := by
      change (if p.2 then s.cell p.1 ∩ D else s.cell p.1 \ D) ⊆ _
      split
      · exact Set.inter_subset_left
      · exact Set.sdiff_subset
    exact (hu p.1).imp (hsub.trans ·) (fun h => h.mono_left hsub)
  have eval (U) : t.val U =
      ∑ i, ((if s.cell i ∩ D ⊆ U then a i else 0) +
        (if s.cell i \ D ⊆ U then b i else 0)) := by
    refine (Fintype.sum_prod_type (fun i : s.I × Bool =>
      if t.cell i ⊆ U then t.weight i else 0)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    rfl
  refine ⟨t, ?_, ht, ?_⟩
  · intro U hu
    refine ⟨hcov U hu, ?_⟩
    rw [eval]
    apply Finset.sum_congr rfl
    intro i _
    rw [cut_inside (hu i) Set.inter_subset_left (ha i) (fun _ _ => Iff.rfl),
      cut_inside (hu i) Set.sdiff_subset (hb i) (fun _ _ => Iff.rfl)]
    split <;> simp [hab]
  · intro U hu
    refine ⟨t.covers_inter (hcov U hu) ht, t.covers_diff (hcov U hu) ht, ?_, ?_⟩
    · rw [eval]
      apply Finset.sum_congr rfl
      intro i _
      rw [off_cell (hb i) (show Disjoint (s.cell i \ D) (U ∩ D) from
        Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2), add_zero]
      exact cut_inside (hu i) Set.inter_subset_left (ha i)
        fun _ hx => ⟨fun h => h.1, fun h => ⟨h,hx.2⟩⟩
    · rw [eval]
      apply Finset.sum_congr rfl
      intro i _
      rw [off_cell (ha i) (show Disjoint (s.cell i ∩ D) (U \ D) from
        Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2), zero_add]
      exact cut_inside (hu i) Set.sdiff_subset (hb i)
        fun _ hx => ⟨fun h => h.1, fun h => ⟨h,hx.2⟩⟩

/-- Resolving one new test only requires being able to split a nonzero
weight into two nonzero weights. If just one side of the cut is inhabited,
it receives the entire original weight. -/
theorem extend_of_split (hs : ∀ q : Q, q ≠ 0 →
    ∃ a b : Q, a ≠ 0 ∧ b ≠ 0 ∧ a + b = q) (hu : IsClopen U) :
    ∃ t : Stage X Q, t.Extends s ∧ t.Covers U := by
  have h (i : s.I) : ∃ a b : Q,
      ((s.cell i ∩ U).Nonempty ↔ a ≠ 0) ∧ ((s.cell i \ U).Nonempty ↔ b ≠ 0) ∧
      a + b = s.weight i := by
    by_cases hi : (s.cell i ∩ U).Nonempty
    · have hq := (s.nonempty_iff i).mp (hi.mono Set.inter_subset_left)
      by_cases hj : (s.cell i \ U).Nonempty
      · obtain ⟨a,b,ha,hb,he⟩ := hs _ hq
        exact ⟨a,b,iff_of_true hi ha,iff_of_true hj hb,he⟩
      · exact ⟨s.weight i, 0, iff_of_true hi hq, by simp [hj], add_zero _⟩
    · have hd := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hi)
      exact ⟨0, s.weight i, by simp [hi], by rw [hd.sdiff_eq_left]; exact s.nonempty_iff i,
        zero_add _⟩
  choose a b ha hb he using h
  obtain ⟨t,ht,hc,_⟩ := s.cut_exists hu a b ha hb he
  exact ⟨t,ht,hc⟩

theorem extend_clopen (hd : DivisibleCone Q) (hu : IsClopen U) :
    ∃ t : Stage X Q, t.Extends s ∧ t.Covers U := by
  refine s.extend_of_split ?_ hu
  intro q hq
  obtain ⟨v,hv⟩ := hd q 2 (by decide)
  have hn : v ≠ 0 := by
    rintro rfl
    exact hq (by simpa using hv.symm)
  exact ⟨v,v,hn,hn,by simpa only [two_nsmul] using hv⟩

end Paper2.ValueStage.Stage
