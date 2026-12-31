import RandomFinitePartitions.Palette

/-! # §3.2. Greedy Borel coloring of bounded balls -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

variable [StandardBorelSpace X]

theorem coloring (B : Geometry E) (n M : ℕ) (bound : ∀ x, (B.W n x).ncard ≤ M) :
    ∃ u : X → ℕ, Measurable u ∧ (∀ x, u x ≤ M) ∧
      ∀ x y, y ∈ B.W n x → u x = u y → x = y := by
  obtain ⟨r,mr,indep⟩ := colors B n
  let D := B.listed.some
  let Y := {f : X → ℕ // Measurable f}
  have step (n' : ℕ) (f : Y) : ∃ w : Y,
      (∀ x, r x ≠ n' → w.val x = f.val x) ∧
      ∀ x, r x = n' → w.val x ≤ M ∧ ∀ y ∈ B.W n x, w.val x ≠ f.val y := by
    let ok (x : X) (i : ℕ) := i ≤ M ∧ ∀ y ∈ B.W n x, i ≠ f.val y
    have b (i) : MeasurableSet {x | ok x i} := by
      have eq (x) : ok x i ↔ i ≤ M ∧ ∀ k, D.atIndex x k ∈ B.W n x →
          i ≠ f.val (D.atIndex x k) := by
        refine and_congr_right fun _ => ⟨fun h k => h _,?_⟩
        intro h y hy
        obtain ⟨k,rfl⟩ := D.locate (B.sub n x y hy)
        exact h k hy
      simp_rw [eq]
      exact ((measurable_const (a := i ≤ M)).and (Measurable.forall fun k =>
        ((B.borel n).comp (measurable_id.prodMk (D.borel k))).imp
          (measurable_const.eq (f.prop.comp (D.borel k))).not)).setOf
    have ex (x) : ∃ i, ok x i := by
      let L := (B.finite n x).toFinset.image f.val
      have size : L.card ≤ M := Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ (B.finite n x)]; exact bound x)
      obtain ⟨i,hi,no⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show L.card < (Finset.range (M+1)).card by simpa using Nat.lt_succ_of_le size)
      exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),fun y hy e =>
        no (Finset.mem_image.mpr ⟨y,(Set.Finite.mem_toFinset _).mpr hy,e.symm⟩)⟩
    refine ⟨⟨fun x => if r x = n' then Nat.find (ex x) else f.val x,
      Measurable.ite (mr.eq measurable_const).setOf (measurable_find ex b) f.prop⟩,
      fun _ ne => ite_eq_right ne,fun x e => ?_⟩
    simp only [e,ite_true]
    exact Nat.find_spec (ex x)
  choose next hn using step
  let f : ℕ → Y := Nat.rec ⟨fun _ => 0,measurable_const⟩ next
  let u (x : X) := (f (r x+1)).val x
  have stay (x : X) (m : ℕ) (e : r x < m) : (f m).val x = u x := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases en : r x = m
      · unfold u
        rw [en]
      exact ((hn m (f m)).1 x en).trans (ih (by omega))
  have avoid (x y : X) (w : y ∈ B.W n x) (lt : r y < r x) : u x ≠ u y := by
    rw [← stay _ _ lt]
    exact ((hn (r x) (f (r x))).2 x rfl).2 y w
  have mu : Measurable u := (measurable_from_prod_countable_right
    (f := fun z : ℕ × X => (f (z.1+1)).val z.2)
    (fun i => (f (i+1)).prop)).comp (mr.prodMk measurable_id)
  refine ⟨u,mu,fun x => ((hn (r x) (f (r x))).2 x rfl).1,?_⟩
  intro x y w eq
  rcases lt_trichotomy (r x) (r y) with lt|e|lt
  · exact (avoid _ _ (B.symm w) lt eq.symm).elim
  · exact indep x y w e
  · exact (avoid _ _ w lt eq).elim

theorem finite_palette (B : Geometry E) (h : UniformBalls B) (r : ℕ) :
    ∃ U : Palette B r, ∀ n, ∃ M, ∀ x, U.paint n x ≤ M := by
  choose M _ hm using h
  choose g mg b a using fun n => coloring B n (M n) (hm n)
  exact ⟨⟨fun n => g (n+r+n),fun _ => mg _,fun _ => a _⟩,fun n => ⟨M (n+r+n),b _⟩⟩

end RandomFinitePartitions.Coupling
