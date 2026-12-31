import FiniteDeadlines.Converse

/-! # §4.4. Countably many choices of partitions and deadlines -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]


variable [StandardBorelSpace X] [Countable G] [MeasurableConstSMul G X]

/-- Code the chosen partition and stage together. There is no need for
one bound on the sizes of cells across all indices. -/
theorem chosen_sequence (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ)
    (P : ℕ → ℕ → Setoid X) (adm : ∀ j i, Admissible G (P j i))
    (t : ℕ → ℕ → X → ℕ) (mt : ∀ j n, Measurable (t j n)) (ag : ∀ j, Agrees G (t j))
    (a : X → ℕ) (ma : Measurable a) (fixed : ∀ ⦃x y⦄, orbitRel G X x y → a x = a y)
    (low : ∀ x, 0 < liminf (fun n => (μ n).M (P (a x) (t (a x) n x)) x) atTop) :
    Hyperfinite G X := by
  let Q (i : ℕ) := P i.unpair.1 i.unpair.2
  let T (n : ℕ) (x : X) := Nat.pair (a x) (t (a x) n x)
  apply theoremC_converse B r Q (fun _ => adm _ _) T
  · intro n
    exact (measurable_of_countable (fun z : ℕ × ℕ => Nat.pair z.1 z.2)).comp
      (ma.prodMk (vary ma (f := fun j => t j n) (fun j => mt j n)))
  · intro x y e
    obtain ⟨N,h⟩ := ag (a y) e
    exact ⟨N,fun n hn => by simp only [T,fixed e,h n hn]⟩
  · simpa only [Q,T,Nat.unpair_pair] using low

/-- §4.4. Choose the first successful entry with its own samples and schedules.
For the collision score first pass to the maximum score by (3). -/
theorem theoremC_list_pointwise (B : Balls G) (μ : ℕ → ℕ → X → Sample G)
    (weights : ∀ j n, Coordinates (μ j n))
    (r : ∀ j x, Reiter fun n => μ j n x)
    (sync : ∀ j, ∀ ⦃x y⦄, orbitRel G X x y → ∀ᶠ n in atTop, μ j n x = μ j n y)
    (P : ℕ → ℕ → Setoid X) (adm : ∀ j i, Admissible G (P j i))
    (t : ℕ → ℕ → X → ℕ) (mt : ∀ j n, Measurable (t j n)) (ag : ∀ j, Agrees G (t j))
    (q : Bool)
    (low : ∀ x, ∃ j, 0 < liminf (fun n => score q (μ j n x) (P j (t j n x)) x) atTop) :
    Hyperfinite G X := by
  let F j n x := (μ j n x).M (P j (t j n x)) x
  let a j x := liminf (fun n => F j n x) atTop
  have ma (j) : Measurable (a j) := Measurable.liminf (fun n =>
    vary (mt j n) (f := fun i x => (μ j n x).M (P j i) x)
      (fun i => (weights j n).maximum (adm j i).test measurable_id))
  have inv (j) {x y : X} (e : orbitRel G X x y) : a j x = a j y := by
    have transfer : a j x = entry false (fun n => μ j n x) (fun n => P j (t j n x)) y :=
      entry_invariant (r j x) _ e
    rw [transfer]
    apply liminf_congr
    obtain ⟨N,hN⟩ := ag j e
    filter_upwards [sync j e,eventually_ge_atTop N] with n hn h
    simp only [score, F, hn, hN n h, Bool.false_eq_true, ite_false]
  have ex (x) : ∃ j, 0 < a j x := by
    obtain ⟨j,h⟩ := low x
    exact ⟨j,to_maximum (μ := fun n => μ j n x) q (P j) (t j) x h⟩
  let i x := Nat.find (ex x)
  have mi : Measurable i := measurable_find ex (fun j =>
    measurableSet_lt measurable_const (ma j))
  have fixed {x y : X} (e : orbitRel G X x y) : i x = i y := by
    apply le_antisymm
    · apply Nat.find_min' (ex x)
      rw [inv _ e]
      exact Nat.find_spec (ex y)
    apply Nat.find_min' (ex y)
    rw [← inv _ e]
    exact Nat.find_spec (ex x)
  let v n x := μ (i x) n x
  let S (k : ℕ) := P k.unpair.1 k.unpair.2
  let u n x := Nat.pair (i x) (t (i x) n x)
  apply pointwise_maximum B (μ := v) _ _ _ S (fun _ => adm _ _) u
  · intro n
    exact (measurable_of_countable (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp
      (mi.prodMk (vary mi (f := fun j => t j n) (fun j => mt j n)))
  · intro x y e
    obtain ⟨N,hN⟩ := ag (i y) e
    exact ⟨N,fun n hn => by simp only [u, fixed e, hN n hn]⟩
  · intro x
    simpa only [a,F,S,u,v,Nat.unpair_pair,i] using Nat.find_spec (ex x)
  · intro n g
    exact vary mi (f := fun j x => (μ j n x).weight g) (fun j => weights j n g)
  · exact fun x => r _ x
  · intro x y e
    simpa only [v,fixed e] using sync (i y) e

/-- The fixed-sample specialization of the same list argument. -/
theorem theoremC_list (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ)
    (P : ℕ → ℕ → Setoid X) (adm : ∀ j i, Admissible G (P j i))
    (t : ℕ → ℕ → X → ℕ) (mt : ∀ j n, Measurable (t j n)) (ag : ∀ j, Agrees G (t j))
    (low : ∀ x, ∃ j, 0 < liminf (fun n => (μ n).M (P j (t j n x)) x) atTop) :
    Hyperfinite G X :=
  theoremC_list_pointwise B (fun _ n _ => μ n) (fun _ _ _ => measurable_const)
    (fun _ _ => r) (fun _ {_ _} _ => Eventually.of_forall fun _ => rfl)
    P adm t mt ag false low

end FiniteDeadlines
