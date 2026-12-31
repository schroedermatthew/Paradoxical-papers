import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.List
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Defs.Filter

/-!
# Paper 3, Appendix B.2: Interval algebra partitions with breakpoints in `H`

Defines `IsIntAlg H U` (finite unions of half-open intervals `[a, b) ⊆ [0, 1)` with endpoints in
`H`), ordered partitions `Partition H`, partition-independent charge evaluation `Partition.chargeOn`,
`IntAlg H`, and countability `countable_intAlg`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace MinimalCenter

/-! #### Step 3: Interval Boolean algebra on `[0, 1)` with endpoints in `H` and charge `π` -/

/-- The Boolean algebra `IntAlg H` consists of subsets `U ⊆ [0, 1)` expressible as a finite
union of half-open intervals `[a, b)` with `a, b ∈ H` and `0 ≤ a ≤ b ≤ 1`. -/
def IsIntAlg (H : AddSubgroup ℝ) (U : Set ℝ) : Prop :=
  ∃ L : List (ℝ × ℝ),
    (∀ p ∈ L, p.1 ∈ H ∧ p.2 ∈ H ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
    U = ⋃ p ∈ L, Set.Ico p.1 p.2

/-- A finite sorted list of breakpoints `0 = xs[0] < xs[1] < ... < xs[k] = 1` in `H`. -/
structure Partition (H : AddSubgroup ℝ) where
  pts : List ℝ
  sorted : pts.Pairwise (· < ·)
  mem_H : ∀ x ∈ pts, x ∈ H
  head_zero : pts.head? = some 0
  last_one : pts.getLast? = some 1

namespace Partition

variable {H : AddSubgroup ℝ}

theorem ne_nil (P : Partition H) : P.pts ≠ [] := fun h => by
  have := P.head_zero; simp [h] at this

theorem length_ge_two (P : Partition H) : 2 ≤ P.pts.length := by
  cases h : P.pts with
  | nil => exact (P.ne_nil h).elim
  | cons a rest =>
    cases rest with
    | nil =>
      have h0 := P.head_zero; have h1 := P.last_one
      rw [h, List.head?_cons] at h0
      rw [h, List.getLast?_singleton] at h1
      have ha0 : a = 0 := Option.some.inj h0
      have ha1 : a = 1 := Option.some.inj h1
      linarith
    | cons b bs => simp

theorem getElem_zero (P : Partition H) :
    P.pts[0]'(by have := P.length_ge_two; omega) = 0 := by
  have h := P.head_zero
  rw [List.head?_eq_getElem?] at h
  rw [List.getElem?_eq_getElem (by have := P.length_ge_two; omega)] at h
  exact Option.some.inj h

theorem getElem_last (P : Partition H) :
    P.pts[P.pts.length - 1]'(by have := P.length_ge_two; omega) = 1 := by
  have h := P.last_one
  rw [List.getLast?_eq_some_getLast P.ne_nil, List.getLast_eq_getElem] at h
  exact Option.some.inj h

theorem getElem_mono_le (P : Partition H) {i j : ℕ} (hi : i < P.pts.length) (hj : j < P.pts.length)
    (hij : i ≤ j) : P.pts[i] ≤ P.pts[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact ((List.pairwise_iff_getElem.mp P.sorted) i j hi hj hlt).le

theorem mem_Icc_of_mem (P : Partition H) {x : ℝ} (hx : x ∈ P.pts) : 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
  have h0 := P.getElem_zero
  have h1 := P.getElem_last
  exact ⟨h0 ▸ P.getElem_mono_le (by have := P.length_ge_two; omega) hidx (Nat.zero_le _),
         h1 ▸ P.getElem_mono_le hidx (by have := P.length_ge_two; omega) (by omega)⟩

/-- Build a `Partition H` from any finite set `S ⊆ H ∩ [0, 1]` by inserting `0` and `1` and sorting. -/
def ofFinset (h1 : (1 : ℝ) ∈ H) (S : Finset ℝ) (hSH : ∀ x ∈ S, x ∈ H)
    (hSbnd : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) : Partition H :=
  let T : Finset ℝ := insert 0 (insert 1 S)
  let L : List ℝ := T.sort (· ≤ ·)
  have hT_mem : ∀ x ∈ L, x ∈ T := fun x hx => (Finset.mem_sort _).mp hx
  have hT_nodup : L.Nodup := Finset.sort_nodup _ _
  have hT_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hT_lt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hT_le ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hT_le i j hi hj hij) (fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hT_nodup
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ := hinj heq
      have : i = j := congrArg Fin.val hfin
      omega)
  have h0T : (0 : ℝ) ∈ L := (Finset.mem_sort _).mpr (Finset.mem_insert_self 0 _)
  have h1T : (1 : ℝ) ∈ L := (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
  have hL_bnd : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    have hxT := hT_mem x hx
    simp only [T, Finset.mem_insert] at hxT
    rcases hxT with rfl | rfl | hxS
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hSbnd x hxS
  { pts := L
    sorted := hT_lt
    mem_H := fun x hx => by
      have hxT := hT_mem x hx
      simp only [T, Finset.mem_insert] at hxT
      rcases hxT with rfl | rfl | hxS
      · exact H.zero_mem
      · exact h1
      · exact hSH x hxS
    head_zero := by
      cases hL : L with
      | nil => simp [hL] at h0T
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq]
        have ha0 : 0 ≤ a := (hL_bnd a (by simp [hL])).1
        rw [hL] at h0T hT_le
        rcases List.mem_cons.mp h0T with h0 | h0
        · exact h0.symm
        · have := (List.pairwise_cons.mp hT_le).1 0 h0
          linarith
    last_one := by
      have hne : L ≠ [] := fun h => by simp [h] at h1T
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
      have hl1 : L.getLast hne ≤ 1 := (hL_bnd _ (List.getLast_mem hne)).2
      obtain ⟨i, hi, hi1⟩ := List.getElem_of_mem h1T
      have hle : L[i] ≤ L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) := by
        by_cases heq : i = L.length - 1
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hT_le) i (L.length - 1) hi _ (by omega)
      rw [List.getLast_eq_getElem] at hl1 ⊢
      linarith }

theorem mem_ofFinset_pts {h1 : (1 : ℝ) ∈ H} {S : Finset ℝ} {hSH : ∀ x ∈ S, x ∈ H}
    {hSbnd : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1} {x : ℝ} (hx : x ∈ S) :
    x ∈ (ofFinset h1 S hSH hSbnd).pts :=
  (Finset.mem_sort _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))

/-- The `j`-th elementary interval `[pts[j], pts[j+1])` for `j : Fin (pts.length - 1)`. -/
def seg (P : Partition H) (j : Fin (P.pts.length - 1)) : Set ℝ :=
  Set.Ico (P.pts[j.1]'(by have := j.2; omega)) (P.pts[j.1 + 1]'(by have := j.2; omega))

theorem seg_left_lt_right (P : Partition H) (j : Fin (P.pts.length - 1)) :
    P.pts[j.1]'(by have := j.2; omega) < P.pts[j.1 + 1]'(by have := j.2; omega) :=
  (List.pairwise_iff_getElem.mp P.sorted) j.1 (j.1 + 1) (by have := j.2; omega) (by have := j.2; omega) (by omega)

theorem seg_subset_Ico (P : Partition H) (j : Fin (P.pts.length - 1)) :
    P.seg j ⊆ Set.Ico (0 : ℝ) 1 := fun x hx => by
  have hlo := (P.mem_Icc_of_mem (List.getElem_mem (show j.1 < P.pts.length by have := j.2; omega))).1
  have hhi := (P.mem_Icc_of_mem (List.getElem_mem (show j.1 + 1 < P.pts.length by have := j.2; omega))).2
  exact ⟨hlo.trans hx.1, hx.2.trans_le hhi⟩

/-- Every `x ∈ [0, 1)` belongs to a unique elementary interval `P.seg j`. -/
theorem existsUnique_seg (P : Partition H) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃! j : Fin (P.pts.length - 1), x ∈ P.seg j := by
  have h0 := P.getElem_zero
  have h1 := P.getElem_last
  let S : Finset (Fin P.pts.length) := Finset.univ.filter fun i => P.pts[i.1] ≤ x
  have h0S : ⟨0, by have := P.length_ge_two; omega⟩ ∈ S := by
    simp [S, h0, hx.1]
  let m : Fin P.pts.length := S.max' ⟨_, h0S⟩
  have hm_le : P.pts[m.1] ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hm_lt : m.1 < P.pts.length - 1 := by
    by_contra hge
    have hmeq : m.1 = P.pts.length - 1 := by have := m.2; omega
    have hm1 : P.pts[m.1] = 1 := by
      rw [← h1]; congr 1
    linarith [hx.2]
  have hm_gt : x < P.pts[m.1 + 1]'(by omega) := by
    by_contra hle; push Not at hle
    have hmem : ⟨m.1 + 1, by omega⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hmax := Finset.le_max' S ⟨m.1 + 1, by omega⟩ hmem
    have : m.1 + 1 ≤ m.1 := hmax
    omega
  refine ⟨⟨m.1, hm_lt⟩, ⟨hm_le, hm_gt⟩, fun j hj => ?_⟩
  ext
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hlt' : j.1 < m.1 := hlt
    have hstep : P.pts[j.1 + 1]'(by have := j.2; omega) ≤ P.pts[m.1] :=
      P.getElem_mono_le (by have := j.2; omega) m.2 (by omega)
    linarith [hj.2, hm_le]
  · have hgt' : m.1 < j.1 := hgt
    have hstep : P.pts[m.1 + 1]'(by omega) ≤ P.pts[j.1]'(by have := j.2; omega) :=
      P.getElem_mono_le (by omega) (by have := j.2; omega) (by omega)
    linarith [hj.1, hm_gt]

/-- `P` refines `U` if every elementary segment `P.seg j` is either `⊆ U` or disjoint from `U`. -/
def Refines (P : Partition H) (U : Set ℝ) : Prop :=
  U ⊆ Set.Ico (0 : ℝ) 1 ∧ ∀ j : Fin (P.pts.length - 1), P.seg j ⊆ U ∨ Disjoint (P.seg j) U

/-- Charge of `U` computed on a refining partition `P` using an additive map `π : H →+ Γ`. -/
def chargeOn {Γ : Type*} [AddCommGroup Γ] (π : H →+ Γ) (P : Partition H) (U : Set ℝ) : Γ :=
  ∑ j : Fin (P.pts.length - 1),
    if P.pts[j.1]'(by have := j.2; omega) ∈ U then
      π ⟨(P.pts[j.1 + 1]'(by have := j.2; omega)) - (P.pts[j.1]'(by have := j.2; omega)),
        H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩
    else 0

/-- Key telescoping lemma: for any `i ≤ k < P.pts.length`, summing `π(pts[j+1] - pts[j])` over
elementary intervals `i ≤ j < k` equals `π(pts[k] - pts[i])`. -/
theorem sum_seg_eq_sub {Γ : Type*} [AddCommGroup Γ] (π : H →+ Γ) (P : Partition H)
    {i k : ℕ} (hi : i ≤ k) (hk : k < P.pts.length) :
    (∑ j ∈ (Finset.univ : Finset (Fin (P.pts.length - 1))).filter (fun j => i ≤ j.1 ∧ j.1 < k),
      π ⟨(P.pts[j.1 + 1]'(by have := j.2; omega)) - (P.pts[j.1]'(by have := j.2; omega)),
        H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩) =
      π ⟨P.pts[k] - P.pts[i]'(by omega),
        H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩ := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    have hemp : (Finset.univ.filter fun j : Fin (P.pts.length - 1) => 0 ≤ j.1 ∧ j.1 < 0) = ∅ := by
      ext j; simp
    rw [hemp, Finset.sum_empty]
    have h0 : (⟨P.pts[0] - P.pts[0],
        H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩ : H) = 0 := by
      ext; simp
    rw [h0, map_zero]
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik
      have hemp : (Finset.univ.filter fun j : Fin (P.pts.length - 1) => k + 1 ≤ j.1 ∧ j.1 < k + 1) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty]
      have h0 : (⟨P.pts[k + 1] - P.pts[k + 1],
          H.sub_mem (P.mem_H _ (List.getElem_mem _)) (P.mem_H _ (List.getElem_mem _))⟩ : H) = 0 := by
        ext; simp
      rw [h0, map_zero]
    · have hik' : i ≤ k := by omega
      let jk : Fin (P.pts.length - 1) := ⟨k, by omega⟩
      have hsplit : (Finset.univ.filter fun j : Fin (P.pts.length - 1) => i ≤ j.1 ∧ j.1 < k + 1) =
          insert jk (Finset.univ.filter fun j : Fin (P.pts.length - 1) => i ≤ j.1 ∧ j.1 < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk, Fin.ext_iff]
        omega
      have hnotmem : jk ∉ (Finset.univ.filter fun j : Fin (P.pts.length - 1) => i ≤ j.1 ∧ j.1 < k) := by
        simp [jk]
      rw [hsplit, Finset.sum_insert hnotmem, ih hik' (by omega), ← map_add]
      congr 1
      ext
      simp only [AddSubgroup.coe_add, jk]
      ring

/-- If `Q` refines `P` (every point of `P.pts` lies in `Q.pts`) and `P` refines `U`,
then `Q` also refines `U` and `Q.chargeOn π U = P.chargeOn π U`. -/
theorem chargeOn_eq_of_subset {Γ : Type*} [AddCommGroup Γ] (π : H →+ Γ)
    {P Q : Partition H} (hPQ : ∀ x ∈ P.pts, x ∈ Q.pts) {U : Set ℝ} (hPU : P.Refines U) :
    Q.Refines U ∧ Q.chargeOn π U = P.chargeOn π U := by
  have hQref : Q.Refines U := by
    refine ⟨hPU.1, fun j => ?_⟩
    have hlt := Q.seg_left_lt_right j
    have hmem01 : Q.pts[j.1]'(by have := j.2; omega) ∈ Set.Ico (0 : ℝ) 1 :=
      Q.seg_subset_Ico j ⟨le_rfl, hlt⟩
    obtain ⟨k, hk, _⟩ := P.existsUnique_seg hmem01
    have hsub : Q.seg j ⊆ P.seg k := by
      intro y hy
      refine ⟨hk.1.trans hy.1, hy.2.trans_le ?_⟩
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem
        (hPQ _ (List.getElem_mem (show k.1 + 1 < P.pts.length by have := k.2; omega)))
      have hidx_gt : j.1 < idx := by
        by_contra hle; push Not at hle
        have := Q.getElem_mono_le hidx (by have := j.2; omega) hle
        linarith [hk.2, hEq]
      have hle := Q.getElem_mono_le (by have := j.2; omega) hidx (by omega : j.1 + 1 ≤ idx)
      linarith [hEq]
    rcases hPU.2 k with h1 | h2
    · exact Or.inl (hsub.trans h1)
    · exact Or.inr (h2.mono_left hsub)
  refine ⟨hQref, ?_⟩
  have hpos_idx : ∀ i : Fin P.pts.length, ∃ idx : Fin Q.pts.length, Q.pts[idx.1] = P.pts[i.1] := fun i => by
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (hPQ _ (List.getElem_mem i.2))
    exact ⟨⟨idx, hidx⟩, heq⟩
  let pos (i : Fin P.pts.length) : Fin Q.pts.length := Classical.choose (hpos_idx i)
  have hpos_eq : ∀ i, Q.pts[(pos i).1] = P.pts[i.1] := fun i => Classical.choose_spec (hpos_idx i)
  have hpos_mono : ∀ i₁ i₂ : Fin P.pts.length, i₁.1 < i₂.1 → (pos i₁).1 < (pos i₂).1 := by
    intro i₁ i₂ hlt
    have hval : Q.pts[(pos i₁).1] < Q.pts[(pos i₂).1] := by
      rw [hpos_eq i₁, hpos_eq i₂]
      exact (List.pairwise_iff_getElem.mp P.sorted) i₁.1 i₂.1 i₁.2 i₂.2 hlt
    by_contra hle; push Not at hle
    have := Q.getElem_mono_le (pos i₂).2 (pos i₁).2 hle
    linarith
  have hpos0 : (pos ⟨0, by have := P.length_ge_two; omega⟩).1 = 0 := by
    have hP0 := P.getElem_zero
    have hQ0 := Q.getElem_zero
    by_contra hne0
    have hlt := (List.pairwise_iff_getElem.mp Q.sorted) 0 (pos ⟨0, by have := P.length_ge_two; omega⟩).1
      (by have := Q.length_ge_two; omega) (pos _).2 (Nat.pos_of_ne_zero hne0)
    rw [hQ0, hpos_eq, hP0] at hlt; linarith
  have hposLast : (pos ⟨P.pts.length - 1, by have := P.length_ge_two; omega⟩).1 = Q.pts.length - 1 := by
    have hP1 := P.getElem_last
    have hQ1 := Q.getElem_last
    by_contra hne1
    have hlt := (List.pairwise_iff_getElem.mp Q.sorted)
      (pos ⟨P.pts.length - 1, by have := P.length_ge_two; omega⟩).1
      (Q.pts.length - 1) (pos _).2 (by have := Q.length_ge_two; omega)
      (by have := (pos ⟨P.pts.length - 1, by have := P.length_ge_two; omega⟩).2; omega)
    rw [hQ1, hpos_eq, hP1] at hlt; linarith
  let grp (k : Fin (P.pts.length - 1)) : Finset (Fin (Q.pts.length - 1)) :=
    Finset.univ.filter fun j =>
      (pos ⟨k.1, by have := k.2; omega⟩).1 ≤ j.1 ∧ j.1 < (pos ⟨k.1 + 1, by have := k.2; omega⟩).1
  have hpart : (Finset.univ : Finset (Fin (Q.pts.length - 1))) = Finset.univ.biUnion grp := by
    ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, grp, Finset.mem_filter]
    let S : Finset (Fin P.pts.length) := Finset.univ.filter fun i => (pos i).1 ≤ j.1
    have h0S : ⟨0, by have := P.length_ge_two; omega⟩ ∈ S := by simp [S, hpos0]
    let m := S.max' ⟨_, h0S⟩
    have hm_le : (pos m).1 ≤ j.1 := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hm_lt : m.1 < P.pts.length - 1 := by
      by_contra hge
      have hmeq : m = ⟨P.pts.length - 1, by have := P.length_ge_two; omega⟩ :=
        Fin.ext (by dsimp; have := m.2; omega)
      have hpos_m : (pos m).1 = Q.pts.length - 1 := by rw [hmeq, hposLast]
      have := j.2; omega
    have hm_gt : j.1 < (pos ⟨m.1 + 1, by omega⟩).1 := by
      by_contra hle; push Not at hle
      have hmem : ⟨m.1 + 1, by omega⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hmax := Finset.le_max' S ⟨m.1 + 1, by omega⟩ hmem
      have : m.1 + 1 ≤ m.1 := hmax
      omega
    exact ⟨⟨m.1, hm_lt⟩, hm_le, hm_gt⟩
  have hdisj_grp : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (P.pts.length - 1))) : Set _) grp := by
    intro k₁ _ k₂ _ hne
    change Disjoint (grp k₁) (grp k₂)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [grp, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (pos ⟨k₁.1 + 1, by have := k₁.2; omega⟩).1 ≤ (pos ⟨k₂.1, by have := k₂.2; omega⟩).1 := by
        by_cases heq : k₁.1 + 1 = k₂.1
        · exact le_of_eq (congrArg (fun x => (pos x).1) (Fin.ext heq))
        · exact (hpos_mono ⟨k₁.1 + 1, by have := k₁.2; omega⟩ ⟨k₂.1, by have := k₂.2; omega⟩ (by dsimp; omega)).le
      omega
    · have hle : (pos ⟨k₂.1 + 1, by have := k₂.2; omega⟩).1 ≤ (pos ⟨k₁.1, by have := k₁.2; omega⟩).1 := by
        by_cases heq : k₂.1 + 1 = k₁.1
        · exact le_of_eq (congrArg (fun x => (pos x).1) (Fin.ext heq))
        · exact (hpos_mono ⟨k₂.1 + 1, by have := k₂.2; omega⟩ ⟨k₁.1, by have := k₁.2; omega⟩ (by dsimp; omega)).le
      omega
  unfold chargeOn
  rw [hpart, Finset.sum_biUnion hdisj_grp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmem_iff : ∀ j ∈ grp k, Q.pts[j.1]'(by have := j.2; omega) ∈ U ↔ P.pts[k.1]'(by have := k.2; omega) ∈ U := by
    intro j hj
    simp only [grp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hQj_mem : Q.pts[j.1]'(by have := j.2; omega) ∈ P.seg k := by
      refine ⟨?_, ?_⟩
      · have := Q.getElem_mono_le (pos ⟨k.1, by have := k.2; omega⟩).2 (by have := j.2; omega) hj.1
        linarith [hpos_eq ⟨k.1, by have := k.2; omega⟩]
      · have := (List.pairwise_iff_getElem.mp Q.sorted) j.1 (pos ⟨k.1 + 1, by have := k.2; omega⟩).1
          (by have := j.2; omega) (pos _).2 hj.2
        linarith [hpos_eq ⟨k.1 + 1, by have := k.2; omega⟩]
    have hPk_mem : P.pts[k.1]'(by have := k.2; omega) ∈ P.seg k := ⟨le_rfl, P.seg_left_lt_right k⟩
    rcases hPU.2 k with hsub | hdisj
    · exact ⟨fun _ => hsub hPk_mem, fun _ => hsub hQj_mem⟩
    · exact ⟨fun h => (Set.disjoint_left.mp hdisj hQj_mem h).elim,
        fun h => (Set.disjoint_left.mp hdisj hPk_mem h).elim⟩
  by_cases hkU : P.pts[k.1]'(by have := k.2; omega) ∈ U
  · simp only [hkU, ↓reduceIte]
    have hcongr : (∑ j ∈ grp k,
        if Q.pts[j.1]'(by have := j.2; omega) ∈ U then
          π ⟨(Q.pts[j.1 + 1]'(by have := j.2; omega)) - (Q.pts[j.1]'(by have := j.2; omega)),
            H.sub_mem (Q.mem_H _ (List.getElem_mem _)) (Q.mem_H _ (List.getElem_mem _))⟩
        else 0) =
      ∑ j ∈ grp k, π ⟨(Q.pts[j.1 + 1]'(by have := j.2; omega)) - (Q.pts[j.1]'(by have := j.2; omega)),
        H.sub_mem (Q.mem_H _ (List.getElem_mem _)) (Q.mem_H _ (List.getElem_mem _))⟩ :=
      Finset.sum_congr rfl fun j hj => by
        have hjU : Q.pts[j.1]'(by have := j.2; omega) ∈ U := (hmem_iff j hj).mpr hkU
        simp only [hjU, ↓reduceIte]
    rw [hcongr]
    have htel := Q.sum_seg_eq_sub π
      (i := (pos ⟨k.1, by have := k.2; omega⟩).1)
      (k := (pos ⟨k.1 + 1, by have := k.2; omega⟩).1)
      (hpos_mono ⟨k.1, by have := k.2; omega⟩ ⟨k.1 + 1, by have := k.2; omega⟩ (by dsimp; omega)).le (pos _).2
    rw [htel]
    congr 1; ext
    simp only [hpos_eq]
  · simp only [hkU, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjU : Q.pts[j.1]'(by have := j.2; omega) ∉ U := fun h => hkU ((hmem_iff j hj).mp h)
    simp only [hjU, ↓reduceIte]

/-- Any two partitions refining `U` give the exact same `chargeOn π U`! -/
theorem chargeOn_eq {Γ : Type*} [AddCommGroup Γ] (π : H →+ Γ) (h1 : (1 : ℝ) ∈ H)
    {P₁ P₂ : Partition H} {U : Set ℝ} (h1U : P₁.Refines U) (h2U : P₂.Refines U) :
    P₁.chargeOn π U = P₂.chargeOn π U := by
  let S : Finset ℝ := P₁.pts.toFinset ∪ P₂.pts.toFinset
  have hSH : ∀ x ∈ S, x ∈ H := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact P₁.mem_H x (List.mem_toFinset.mp h)
    · exact P₂.mem_H x (List.mem_toFinset.mp h)
  have hSbnd : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact P₁.mem_Icc_of_mem (List.mem_toFinset.mp h)
    · exact P₂.mem_Icc_of_mem (List.mem_toFinset.mp h)
  let Q := Partition.ofFinset h1 S hSH hSbnd
  have h1Q : ∀ x ∈ P₁.pts, x ∈ Q.pts := fun x hx =>
    Partition.mem_ofFinset_pts (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have h2Q : ∀ x ∈ P₂.pts, x ∈ Q.pts := fun x hx =>
    Partition.mem_ofFinset_pts (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
  exact (chargeOn_eq_of_subset π h1Q h1U).2.symm.trans (chargeOn_eq_of_subset π h2Q h2U).2

end Partition

/-- A set `U ⊆ [0, 1)` belongs to `IsIntAlg H` iff it is refined by some `Partition H`! -/
theorem isIntAlg_iff_exists_partition {H : AddSubgroup ℝ} (h1 : (1 : ℝ) ∈ H) (U : Set ℝ) :
    IsIntAlg H U ↔ ∃ P : Partition H, P.Refines U := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    let S : Finset ℝ := (L.map Prod.fst).toFinset ∪ (L.map Prod.snd).toFinset
    have hSH : ∀ x ∈ S, x ∈ H := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h); exact (hL p hp).1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h); exact (hL p hp).2.1
    have hSbnd : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact ⟨(hL p hp).2.2.1, (hL p hp).2.2.2.1.trans (hL p hp).2.2.2.2⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact ⟨(hL p hp).2.2.1.trans (hL p hp).2.2.2.1, (hL p hp).2.2.2.2⟩
    let P := Partition.ofFinset h1 S hSH hSbnd
    refine ⟨P, fun x hx => ?_, fun j => ?_⟩
    · simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨p, hp, hxp⟩
      exact ⟨(hL p hp).2.2.1.trans hxp.1, hxp.2.trans_le (hL p hp).2.2.2.2⟩
    · by_cases hmem : P.pts[j.1]'(by have := j.2; omega) ∈ ⋃ p ∈ L, Set.Ico p.1 p.2
      · left
        simp only [Set.mem_iUnion] at hmem
        rcases hmem with ⟨p, hp, hlo, hhi⟩
        intro y hy
        simp only [Set.mem_iUnion]
        refine ⟨p, hp, hlo.trans hy.1, hy.2.trans_le ?_⟩
        have hp2 : p.2 ∈ P.pts :=
          Partition.mem_ofFinset_pts (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hp2
        have hlt : j.1 < idx := by
          by_contra hle; push Not at hle
          have := P.getElem_mono_le hidx (by have := j.2; omega) hle
          linarith [hEq]
        have := P.getElem_mono_le (by have := j.2; omega) hidx (by omega : j.1 + 1 ≤ idx)
        linarith [hEq]
      · right
        rw [Set.disjoint_left]
        intro y hy hyU
        simp only [Set.mem_iUnion] at hyU
        rcases hyU with ⟨p, hp, hlo, hhi⟩
        apply hmem
        simp only [Set.mem_iUnion]
        refine ⟨p, hp, ?_, hy.1.trans_lt hhi⟩
        have hp1 : p.1 ∈ P.pts :=
          Partition.mem_ofFinset_pts (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hp1
        have hle : idx ≤ j.1 := by
          by_contra hgt; push Not at hgt
          have := P.getElem_mono_le (by have := j.2; omega) hidx (by omega : j.1 + 1 ≤ idx)
          linarith [hy.2, hEq]
        have := P.getElem_mono_le hidx (by have := j.2; omega) hle
        linarith [hEq]
  · rintro ⟨P, hPU⟩
    let js : List (Fin (P.pts.length - 1)) :=
      (List.finRange (P.pts.length - 1)).filter fun j => decide (P.pts[j.1]'(by have := j.2; omega) ∈ U)
    let L : List (ℝ × ℝ) := js.map fun j =>
      (P.pts[j.1]'(by have := j.2; omega), P.pts[j.1 + 1]'(by have := j.2; omega))
    refine ⟨L, fun p hp => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨P.mem_H _ (List.getElem_mem _), P.mem_H _ (List.getElem_mem _),
        (P.mem_Icc_of_mem (List.getElem_mem _)).1,
        (P.seg_left_lt_right j).le,
        (P.mem_Icc_of_mem (List.getElem_mem _)).2⟩
    · ext x
      simp only [Set.mem_iUnion, L, js, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · intro hxU
        obtain ⟨j, hj, _⟩ := P.existsUnique_seg (hPU.1 hxU)
        have hleft : P.pts[j.1]'(by have := j.2; omega) ∈ U := by
          rcases hPU.2 j with hsub | hdisj
          · exact hsub ⟨le_rfl, P.seg_left_lt_right j⟩
          · exact (Set.disjoint_left.mp hdisj hj hxU).elim
        exact ⟨_, ⟨j, hleft, rfl⟩, hj⟩
      · rintro ⟨_, ⟨j, hleft, rfl⟩, hx⟩
        rcases hPU.2 j with hsub | hdisj
        · exact hsub hx
        · exact (Set.disjoint_left.mp hdisj ⟨le_rfl, P.seg_left_lt_right j⟩ hleft).elim

/-- The Boolean algebra type `IntAlg H` of finite unions of `H`-endpoint intervals in `[0, 1)`. -/
abbrev IntAlg (H : AddSubgroup ℝ) := {U : Set ℝ // IsIntAlg H U}

theorem countable_intAlg {H : AddSubgroup ℝ} [Countable H] : Countable (IntAlg H) := by
  let f : List (H × H) → Set ℝ := fun L => ⋃ p ∈ L, Set.Ico (p.1 : ℝ) (p.2 : ℝ)
  have hsurj : ∀ U : IntAlg H, ∃ L : List (H × H), f L = U.1 := by
    rintro ⟨U, L, hL, rfl⟩
    let L' : List (H × H) := L.attach.map fun ⟨p, hp⟩ => (⟨p.1, (hL p hp).1⟩, ⟨p.2, (hL p hp).2.1⟩)
    refine ⟨L', ?_⟩
    ext x
    simp only [f, L', Set.mem_iUnion, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩
    · rintro ⟨p, hp, hx⟩; exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
  let g : IntAlg H → List (H × H) := fun U => Classical.choose (hsurj U)
  have hginj : Function.Injective g := fun U V h => by
    apply Subtype.ext
    rw [← Classical.choose_spec (hsurj U), ← Classical.choose_spec (hsurj V)]
    exact congrArg f h
  exact Function.Injective.countable hginj

end MinimalCenter
end Paper3
