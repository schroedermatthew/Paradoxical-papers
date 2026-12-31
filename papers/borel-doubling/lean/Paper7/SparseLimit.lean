import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Paper7.SparseBase

/-! # Paper 7 §13.3. Clopen stages and a Borel limit matching

Visit a countable open basis. Each clopen deletion records the graph
of one fixed involution. No vertex can appear at two different stages.
The union of the deleted domains is open and dense, so even the stronger
conclusion that the unmatched set is closed and nowhere dense holds.
-/

noncomputable section
open Classical Set Function TopologicalSpace

namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W)

private theorem basis [SecondCountableTopology W] :
    ∃ O : ℕ → Set W, (∀ n, IsOpen (O n)) ∧
      ∀ V : Set W, IsOpen V → V.Nonempty → ∃ n, (O n).Nonempty ∧ O n ⊆ V := by
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis W
  obtain ⟨O,eq⟩ := (hB.insert ∅).exists_eq_range ⟨∅,mem_insert _ _⟩
  refine ⟨O,?_,?_⟩
  · intro n
    have h : O n ∈ insert ∅ B := by rw [eq]; exact mem_range_self _
    rcases mem_insert_iff.mp h with a|b
    · rw [a]
      exact isOpen_empty
    · exact hb.isOpen b
  · rintro V op ⟨x,hx⟩
    obtain ⟨v,hv,vx,sub⟩ := hb.exists_subset_of_mem_open hx op
    have h : v ∈ range O := by rw [← eq]; exact mem_insert_of_mem _ hv
    obtain ⟨n,rfl⟩ := h
    exact ⟨n,⟨x,vx⟩,sub⟩

private theorem stages [SecondCountableTopology W]
    (P : ℕ → Set W → Prop) (start : P 0 univ)
    (extend : ∀ n U, IsClopen U → P n U → ∀ O : Set W, IsOpen O →
      ∃ (i : I) (D : Set W), IsClopen D ∧ D ⊆ U ∧
        (∀ x ∈ D, C.τ i x ∈ D ∧ C.τ i x ≠ x) ∧
        P (n+1) (U \ D) ∧ (O.Nonempty → ∃ x ∈ O, x ∉ U \ D)) :
    ∃ (i : ℕ → I) (D : ℕ → Set W),
      (∀ n, IsClopen (D n)) ∧
      (∀ n x, x ∈ D n → C.τ (i n) x ∈ D n ∧ C.τ (i n) x ≠ x) ∧
      (∀ n m x, x ∈ D n → x ∈ D m → n = m) ∧ Dense (⋃ n, D n) := by
  obtain ⟨O,op,b⟩ := basis (W := W)
  let State := fun n => {U : Set W // IsClopen U ∧ P n U}
  choose tag piece clo sub swap ok hit using fun n (s : State n) =>
    extend n s.val s.property.1 s.property.2 (O n) (op n)
  let next := fun n (s : State n) => (⟨s.val \ piece n s,
    s.property.1.diff (clo n s),ok n s⟩ : State (n+1))
  let s : ∀ n, State n := Nat.rec (motive := State) ⟨univ,isClopen_univ,start⟩ next
  let U := fun n => (s n).val
  let D := fun n => piece n (s n)
  have step (n) : U (n+1) = U n \ D n := rfl
  have mono : Antitone U := antitone_nat_of_succ_le fun n x hx => (step n ▸ hx : x ∈ U n \ D n).1
  have strict (n m : ℕ) (x : W) (hn : x ∈ D n) (hm : x ∈ D m) (lt : n < m) : False := by
    have h := mono (show n+1 ≤ m from lt) (sub m (s m) hm)
    rw [step] at h
    exact h.2 hn
  refine ⟨fun n => tag n (s n),D,fun n => clo n (s n),fun n => swap n (s n),?_,?_⟩
  · intro n m x hn hm
    exact le_antisymm (le_of_not_gt (strict m n x hm hn)) (le_of_not_gt (strict n m x hn hm))
  · rw [dense_iff_inter_open]
    intro V hv ne
    obtain ⟨n,hO,hsub⟩ := b V hv ne
    obtain ⟨x,hx,out⟩ := hit n (s n) hO
    refine ⟨x,hsub hx,?_⟩
    by_contra h
    have all (k) : x ∈ U k := by
      induction k with
      | zero => exact mem_univ _
      | succ k ih =>
        rw [step]
        exact ⟨ih,fun hk => h (mem_iUnion.mpr ⟨k,hk⟩)⟩
    exact out (all (n+1))

variable [T2Space W] [MeasurableSpace W] [BorelSpace W]

/-- Countably many disjoint clopen domains together give a Borel graph.
Its domain is the union of the given domains. -/
theorem assemble (i : ℕ → I) (D : ℕ → Set W)
    (clo : ∀ n, IsClopen (D n))
    (swap : ∀ n x, x ∈ D n → C.τ (i n) x ∈ D n ∧ C.τ (i n) x ≠ x)
    (uniq : ∀ n m x, x ∈ D n → x ∈ D m → n = m) (dense : Dense (⋃ n, D n))
    [SecondCountableTopology W] : C.Full := by
  let R := ⋃ n, {p : W × W | p.1 ∈ D n ∧ C.τ (i n) p.1 = p.2}
  have mem (x y : W) : (x,y) ∈ R ↔ ∃ n, x ∈ D n ∧ C.τ (i n) x = y := mem_iUnion
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · refine MeasurableSet.iUnion fun n => ?_
    have h : IsClosed {p : W × W | C.τ (i n) p.1 = p.2} :=
      isClosed_eq ((C.τ (i n)).continuous.comp continuous_fst) continuous_snd
    exact (((clo n).isClosed.preimage continuous_fst).inter h).measurableSet
  · intro x y h
    obtain ⟨n,hx,rfl⟩ := (mem x y).mp h
    exact ⟨(swap n x hx).2.symm,i n,rfl⟩
  · intro x y h
    obtain ⟨n,hx,rfl⟩ := (mem x y).mp h
    exact (mem _ _).mpr ⟨n,(swap n x hx).1,C.inv _ _⟩
  · intro x y z hy hz
    obtain ⟨n,hn,rfl⟩ := (mem x y).mp hy
    obtain ⟨m,hm,rfl⟩ := (mem x z).mp hz
    rw [uniq n m x hn hm]
  · have e : {x | ¬ ∃ y, (x,y) ∈ R} = (⋃ n, D n)ᶜ := by
      ext x
      simp only [mem_ofPred_eq,mem,mem_compl_iff,mem_iUnion]
      exact not_congr ⟨fun ⟨_,n,hx,_⟩ => ⟨n,hx⟩,fun ⟨n,hx⟩ => ⟨_,n,hx,rfl⟩⟩
    rw [e]
    exact (isClosed_compl_and_isNowhereDense_compl.mpr
      ⟨isOpen_iUnion fun n => (clo n).isOpen,dense⟩).2.isMeagre

theorem limit [SecondCountableTopology W]
    (P : ℕ → Set W → Prop) (start : P 0 univ)
    (extend : ∀ n U, IsClopen U → P n U → ∀ O : Set W, IsOpen O →
      ∃ (i : I) (D : Set W), IsClopen D ∧ D ⊆ U ∧
        (∀ x ∈ D, C.τ i x ∈ D ∧ C.τ i x ≠ x) ∧
        P (n+1) (U \ D) ∧ (O.Nonempty → ∃ x ∈ O, x ∉ U \ D)) :
    C.Full := by
  obtain ⟨i,D,clo,swap,uniq,dense⟩ := C.stages P start extend
  exact C.assemble i D clo swap uniq dense

end Paper7.Sparse.Chart
