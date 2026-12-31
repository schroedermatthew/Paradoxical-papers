import SparseErrors.Units

/-! # §4.3. Finite lists of outgoing moves and incoming slots -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Units
variable {E : Type} {q k : ℕ}

/-- Index enough members of each possible outgoing list, independently
of the point once the list has been read. -/
theorem select [Nonempty E] (q : ℕ) :
    ∃ f : Finset E → Fin (q+1) → E, ∀ s, q+1 ≤ s.card →
      Function.Injective (f s) ∧ ∀ a, f s a ∈ s := by
  have ex (s : Finset E) : ∃ f : Fin (q+1) → E, q+1 ≤ s.card → Function.Injective f ∧ ∀ a, f a ∈ s := by
    by_cases h : q+1 ≤ s.card
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (q+1)) ≤ Fintype.card (↥s) by simpa using h)
      exact ⟨fun i => (e i).val,fun _ => ⟨Subtype.val_injective.comp e.injective,fun a => (e a).prop⟩⟩
    exact ⟨fun _ => Classical.arbitrary E,fun n => (h n).elim⟩
  exact Classical.skolem.mp ex

theorem number (q k : ℕ) (pos : 0 < q) :
    ∃ f : Finset E → Fin k → E → Fin q, ∀ s, k * s.card ≤ q →
      ∀ i j a b, a ∈ s → b ∈ s → f s i a = f s j b → i = j ∧ a = b := by
  have ex (s : Finset E) : ∃ f : Fin k → E → Fin q, k * s.card ≤ q → ∀ i j a b, a ∈ s → b ∈ s → f i a = f j b → i = j ∧ a = b := by
    have d : Fin q := ⟨0,pos⟩
    by_cases h : k * s.card ≤ q
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin k × ↥s) ≤ Fintype.card (Fin q) by simpa using h)
      refine ⟨fun i a => if v : a ∈ s then e (i,⟨a,v⟩) else d,?_⟩
      intro _ i j a b ha hb eq
      simp only [dite_eq_left ha,dite_eq_left hb] at eq
      have w := e.injective eq
      exact ⟨congrArg Prod.fst w,congrArg (fun z => z.2.val) w⟩
    exact ⟨fun _ _ => d,fun n => (h n).elim⟩
  exact Classical.skolem.mp ex

variable {L : Finset G} {C A : Set X} {m : X → X → ℝ}

omit [MeasurableSpace X] in
theorem lands (t : IsTransfer L C A (2*k) m) (x : X) (a : Ticket L q)
    (ha : a ∈ outgoing L q m x) :
    a.1.val • x ∈ A ∧ a ∈ incoming L q m (a.1.val • x) := by
  have h := (Finset.mem_filter.mp ha).2
  have pos : (0 : ℝ) < ((a.2.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ne : share L m a.1.val x ≠ 0 := by
    intro eq
    simp only [eq,mul_zero] at h
    exact pos.not_ge h
  have nz : m x (a.1.val • x) ≠ 0 := by
    intro eq
    simp [share,eq] at ne
  refine ⟨(t.support _ _ nz).2.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simpa only [inv_smul_smul] using h

theorem eq_list [Countable E] (s : X → Finset E) (hs : ∀ a, Measurable fun x => a ∈ s x)
    (v : Finset E) : Measurable fun x => s x = v := by
  simp only [Finset.ext_iff]
  exact Measurable.forall fun a => (hs a).iff measurable_const

variable [MeasurableEq X] [MeasurableConstSMul G X]

theorem measurable_list (t : BorelTransfer L C A (2*k) m) (q : ℕ) (o : G → X → X)
    (mo : ∀ g, Measurable (o g)) (s : Finset (Ticket L q)) :
    Measurable fun x => list L q (fun g => share L m g (o g x)) = s := by
  apply eq_list
  intro a
  have r (l : G) : Measurable (share L m l) :=
    Measurable.ite (measurable_first L l) (t.measurable.comp
      (measurable_id.prodMk (measurable_const_smul l))) measurable_const
  simp only [list,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (measurableSet_le measurable_const (measurable_const.mul
    ((r _).comp (mo _)))).mem

end Units
end SparseErrors
