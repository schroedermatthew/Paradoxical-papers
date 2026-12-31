import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Data.Finset.Union

/-! # §2. Borel finite lists with repetitions and countable proper coloring -/

noncomputable section
open scoped Classical
open Set
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace X]

/-- The valid entries of a countable Borel enumeration give exactly the
finite set at each point. Empty sets and repetitions are allowed. -/
def Listed (U : X → Finset X) : Prop :=
  ∃ e : ℕ → X → X, (∀ n, Measurable (e n)) ∧
    (∀ n, Measurable fun x => e n x ∈ U x) ∧ ∀ x y, y ∈ U x → ∃ n, e n x = y

namespace Listed
variable {U V : X → Finset X} {Y : Type} [MeasurableSpace Y]

theorem some (u : Listed U) {f : Y → X} (m : Measurable f) (P : Y → X → Prop)
    (test : ∀ g : Y → X, Measurable g → Measurable fun y => P y (g y)) :
    Measurable fun y => ∃ z ∈ U (f y), P y z := by
  obtain ⟨e,a,b,c⟩ := u
  have eq : (fun y => ∃ z ∈ U (f y), P y z) =
      fun y => ∃ n, e n (f y) ∈ U (f y) ∧ P y (e n (f y)) := by
    funext y
    apply propext
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨n,rfl⟩ := c _ _ hz
      exact ⟨_,hz,h⟩
    rintro ⟨n,hz,h⟩
    exact ⟨_,hz,h⟩
  rw [eq]
  exact Measurable.exists fun n => ((b n).comp m).and (test _ ((a n).comp m))

theorem each (u : Listed U) {f : Y → X} (m : Measurable f) (P : Y → X → Prop)
    (test : ∀ g : Y → X, Measurable g → Measurable fun y => P y (g y)) :
    Measurable fun y => ∀ z ∈ U (f y), P y z := by
  simpa only [not_exists,not_and,not_not] using
    (u.some m (fun y x => ¬ P y x) (fun g e => (test g e).not)).not

variable [MeasurableEq X]

theorem check (u : Listed U) {f g : Y → X} (m : Measurable f) (n : Measurable g) :
    Measurable fun y => g y ∈ U (f y) := by
  simpa only [exists_prop,exists_eq_right] using
    u.some m (fun y z => z = g y) (fun _ e => e.eq n)

theorem biUnion (u : Listed U) (v : Listed V) : Listed fun x => (U x).biUnion V := by
  obtain ⟨e,a,_,c⟩ := (show Listed U from u)
  obtain ⟨d,b,_,t⟩ := (show Listed V from v)
  obtain ⟨i,onto⟩ := exists_surjective_nat (ℕ × ℕ)
  let F (n) := d (i n).2 ∘ e (i n).1
  have m (n) : Measurable (F n) := (b _).comp (a _)
  refine ⟨F,m,?_,?_⟩
  · intro n
    simp_rw [Finset.mem_biUnion]
    exact u.some measurable_id (fun x y => F n x ∈ V y) (fun _ h => v.check h (m _))
  intro x y hy
  obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨k,rfl⟩ := c _ _ hz
  obtain ⟨l,rfl⟩ := t _ _ h
  obtain ⟨n,en⟩ := onto (k,l)
  exact ⟨n,by simp [F,en]⟩

theorem union (u : Listed U) (v : Listed V) : Listed fun x => U x ∪ V x := by
  obtain ⟨e,a,_,c⟩ := (show Listed U from u)
  obtain ⟨d,b,_,t⟩ := (show Listed V from v)
  obtain ⟨i,onto⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
  let F (n) := Sum.elim e d (i n)
  have m (n) : Measurable (F n) := by
    unfold F
    cases i n
    · exact a _
    exact b _
  refine ⟨F,m,?_,?_⟩
  · intro n
    simp_rw [Finset.mem_union]
    exact (u.check measurable_id (m _)).or (v.check measurable_id (m _))
  intro x y hy
  rcases Finset.mem_union.mp hy with h | h
  · obtain ⟨k,rfl⟩ := c _ _ h
    obtain ⟨n,en⟩ := onto (Sum.inl k)
    exact ⟨n,by simp [F,en]⟩
  obtain ⟨k,rfl⟩ := t _ _ h
  obtain ⟨n,en⟩ := onto (Sum.inr k)
  exact ⟨n,by simp [F,en]⟩

omit [MeasurableEq X] in
theorem separate [StandardBorelSpace X] (u : Listed U) :
    ∃ c : X → ℕ, Measurable c ∧ ∀ x y, y ∈ U x → c y = c x → y = x := by
  let := upgradeStandardBorel X
  obtain ⟨B,hB⟩ := TopologicalSpace.exists_seq_basis X
  let ok (x : X) (n : ℕ) := x ∈ B n ∧ ∀ y ∈ U x, y ∈ B n → y = x
  have ex (x) : ∃ n, ok x n := by
    let S : Set X := ↑(U x) \ {x}
    have sf : S.Finite := (U x).finite_toSet.sdiff
    obtain ⟨_,⟨n,rfl⟩,hx,sub⟩ :=
      hB.exists_subset_of_mem_open (show x ∈ Sᶜ by simp [S]) sf.isClosed.isOpen_compl
    exact ⟨n,hx,fun y hy b => by_contra fun ne => sub b ⟨hy,ne⟩⟩
  have test (n) : MeasurableSet {x | ok x n} := by
    have mb := (hB.isOpen (mem_range_self n)).measurableSet
    exact (mb.mem.and (u.each measurable_id (fun x y => y ∈ B n → y = x)
      (fun _ h => (mb.mem.comp h).imp (h.eq measurable_id)))).setOf
  refine ⟨fun x => Nat.find (ex x),Measurable.find (f := fun i _ => i)
    (p := fun i x => ok x i) (fun _ => measurable_const) test ex,?_⟩
  intro x y hy h
  change Nat.find (ex y) = Nat.find (ex x) at h
  exact (Nat.find_spec (ex x)).2 y hy (by rw [← h]; exact (Nat.find_spec (ex y)).1)

end Listed

end LampDimension.Local
