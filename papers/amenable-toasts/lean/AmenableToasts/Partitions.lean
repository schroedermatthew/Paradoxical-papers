import AmenableToasts.Moves
import Weiss.Base
import Weiss.Phase

/-! # Partitions that are good infinitely often

This file is adapted from `Weiss/End.lean` of RayjunWang's proof (Apache License 2.0). There the
finite set `S (n+2)` has to contain the displacements of the partitions of stage `n`. Here it has to
contain an arbitrary finite set that depends on `S n` and on these displacements. The choice of the
finite sets and of the positions is the same. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj SymmMoves)
open Weiss (Row RowSupply PhaseData PhaseIndex)

variable {G X : Type*} [Group G] [MulAction G X]

/-- A finite symmetric set that contains `1` and `A`. -/
def hull (A : Finset G) : Finset G := insert 1 (A ∪ A⁻¹)

theorem sub_hull (A : Finset G) : A ⊆ hull A :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

theorem symm_hull (A : Finset G) : SymmMoves (hull A) := by
  refine ⟨Finset.mem_insert_self _ _,fun g hg => ?_⟩
  rcases Finset.mem_insert.mp hg with rfl|h
  · rw [inv_one]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
    · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

/-- Increasing finite sets that exhaust the group. Each of them contains a finite set that may
depend on the two sets before it. -/
theorem schedule [Countable G]
    (mesh : ℕ → {S : Finset G // SymmMoves S} → {S : Finset G // SymmMoves S} → Finset G) :
    ∃ s : ℕ → {S : Finset G // SymmMoves S}, Monotone (fun n => (s n).val) ∧
      (∀ g : G, ∃ n, g ∈ (s n).val) ∧ ∀ n, mesh n (s n) (s (n+1)) ⊆ (s (n+2)).val := by
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let up (A : Finset G) : {S : Finset G // SymmMoves S} := ⟨hull A,symm_hull A⟩
  let s : ℕ → {S : Finset G // SymmMoves S} :=
    Nat.twoStepInduction (motive := fun _ => {S : Finset G // SymmMoves S}) (up ∅) (up ∅)
      (fun n A B => up (insert (e n) (B.val ∪ mesh n A B)))
  have big (n : ℕ) : insert (e n) ((s (n+1)).val ∪ mesh n (s n) (s (n+1))) ⊆ (s (n+2)).val :=
    sub_hull _
  refine ⟨s,monotone_nat_of_le_succ ?_,fun g => ?_,fun n _ h => big n
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩
  · rintro (_|n)
    · exact le_rfl
    · exact fun _ h => big n (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  · obtain ⟨n,rfl⟩ := he g
    exact ⟨n+2,big n (Finset.mem_insert_self _ _)⟩

/-- **Lemma 8.** Let a row with the bound `M n` and the length `M (n+1)+1` be given for every `n`.
There are six Borel choices of a position in each row such that for every point `x` infinitely often
one of them is constant on the set `S n` applied to `x`, and the function of the row grows by less
than one at the chosen position. -/
theorem lemma8 [MeasurableSpace X] {w : ℕ} {S : ℕ → Finset G} (up : ∀ n, S n ⊆ S (n+1))
    {M : ℕ → ℕ} (row : ∀ n, Row (S n) X w n (M n) (M (n+1)+1)) :
    ∃ f : ℕ → PhaseIndex → X → ℕ, (∀ n p, Measurable (f n p)) ∧
      (∀ n p x, 1 ≤ f n p x ∧ f n p x ≤ M (n+1)+1) ∧
      ∀ x N, ∃ n ≥ N, ∃ p, (∀ y, Adj (S n) x y → f n p y = f n p x) ∧
        (row n).F x (f n p x)-(row n).F x (f n p x-1) < 1 := by
  have phase : PhaseData (fun n => M (n+1)+1) M (fun n => (Adj (S n) : X → X → Prop))
      (fun n => (row n).F) := {
    pos := fun _ => Nat.succ_pos _
    next := fun _ => rfl
    inc := fun n _ _ h => adj_mono (up n) h
    meas := fun n j _ => (row n).borel j
    zero := fun n => (row n).zero
    bounds := fun n x j _ => (row n).bounds x j
    step := fun n x j _ => (row n).incr x j
    space := fun n x y h j _ => (row n).space x y h j }
  obtain ⟨f,hf,slot,often⟩ := phase.slots
  refine ⟨f,hf,slot,fun x N => ?_⟩
  obtain ⟨n,hn,p,inc,const⟩ := often x N
  exact ⟨n,hn,p,const,inc⟩

/-- **The partitions of Proposition 9**, for rows of width `w`. There are `6*w` partitions at each
stage. The classes at stage `n` have displacement in the finite set `E n`, and `S (n+2)` contains
the finite set that `μ` prescribes for `S n` and `E n`. For every point `x` there are infinitely
many stages `n` with a partition in which one class contains all points to which an element of `S n`
takes `x`. -/
theorem partitions [Countable G] [MeasurableSpace X] [StandardBorelSpace X] {w : ℕ}
    (hs : RowSupply G X w) (μ : Finset G → Finset G → Finset G) :
    ∃ (S E : ℕ → Finset G) (P : ℕ → PhaseIndex × Fin w → X → X → Prop),
      Monotone S ∧ (∀ n, SymmMoves (S n)) ∧ (∀ g : G, ∃ n, g ∈ S n) ∧
      (∀ n, 1 ∈ E n) ∧ (∀ n, μ (S n) (E n) ⊆ S (n+2)) ∧
      (∀ n i, Equivalence (P n i)) ∧ (∀ n i, Bounded (E n) (P n i)) ∧
      ∀ x N, ∃ n ≥ N, ∃ i, ∀ y, Adj (S n) x y → P n i x y := by
  -- choose all thresholds, then the finite sets, then the rows
  have supply (n : ℕ) (A : {S : Finset G // SymmMoves S}) :
      ∃ k : ℕ, ∀ q : ℕ, Nonempty (Row A.val X w n k q) := hs n _ A.property
  choose k hk using supply
  let row (n : ℕ) (A B : {S : Finset G // SymmMoves S}) : Row A.val X w n (k n A) (k (n+1) B+1) :=
    Classical.choice (hk n A _)
  let disp {A : Finset G} {n K Q : ℕ} (r : Row A X w n K Q) : Finset G := insert 1 (r.D⁻¹*r.D)
  obtain ⟨s,mono,exh,gap⟩ := schedule fun n A B => μ A.val (disp (row n A B))
  let r (n : ℕ) := row n (s n) (s (n+1))
  obtain ⟨f,hf,slot,often⟩ := lemma8 (fun n => mono (Nat.le_succ n)) r
  -- the label of a point is its position together with its center there
  let key (n : ℕ) (i : PhaseIndex × Fin w) (x : X) := (f n i.1 x,(r n).z (f n i.1 x-1) i.2 x)
  have hkey (n : ℕ) (i : PhaseIndex × Fin w) : Measurable (key n i) := by
    have hz : Measurable fun p : ℕ × X => (r n).z (p.1-1) i.2 p.2 :=
      measurable_from_prod_countable_right fun j => (r n).meas (j-1) i.2
    exact (hf n i.1).prodMk (hz.comp ((hf n i.1).prodMk measurable_id))
  refine ⟨fun n => (s n).val,fun n => disp (r n),fun n i x y => key n i x = key n i y,mono,
    fun n => (s n).property,exh,fun n => Finset.mem_insert_self _ _,gap,
    fun n i => ⟨fun _ => rfl,Eq.symm,Eq.trans⟩,fun n i => ⟨?_,fun x y h => ?_⟩,fun x N => ?_⟩
  · exact measurableSet_eq_fun ((hkey n i).comp measurable_fst) ((hkey n i).comp measurable_snd)
  · obtain ⟨g,hg,e⟩ := (r n).disp (f n i.1 x-1) i.2 x
    obtain ⟨g',hg',e'⟩ := (r n).disp (f n i.1 y-1) i.2 y
    refine ⟨g'⁻¹*g,Finset.mem_insert_of_mem (Finset.mul_mem_mul (Finset.inv_mem_inv hg') hg),?_⟩
    rw [mul_smul,e,show (r n).z (f n i.1 x-1) i.2 x = (r n).z (f n i.1 y-1) i.2 y from
      congrArg Prod.snd h,← e',inv_smul_smul]
  · obtain ⟨n,hn,c,const,inc⟩ := often x N
    obtain ⟨lo,hi⟩ := slot n c x
    have lt : (r n).F x (f n c x-1+1)-(r n).F x (f n c x-1) < 1 := by
      rw [Nat.sub_add_cancel lo]
      exact inc
    obtain ⟨a,ha⟩ := (r n).pad x _ (by omega) lt
    refine ⟨n,hn,(c,a),fun y hy => ?_⟩
    simp only [key,const y hy,ha y hy]

end AmenableToasts
