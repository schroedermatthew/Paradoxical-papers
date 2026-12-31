import SubexponentialRanks.Paths
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # Lemma 2. Coloring a bounded degree Borel graph -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

theorem forallNeighbors (G : LocallyFinite R) {p : X → X → Prop}
    (m : Measurable fun z : X × X => p z.1 z.2) :
    Measurable fun x => ∀ y, R x y → p x y := by
  simpa using (search G (p := fun x y => ¬ p x y) m.not).not

theorem colors (G : LocallyFinite R) :
    ∃ u : X → ℕ, Measurable u ∧ ∀ x y, R x y → u x = u y → x = y := by
  obtain ⟨a,ma,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨e,he⟩ := exists_surjective_nat (Finset (ℕ × Bool))
  let matchAt (i : ℕ) (x : X) := ∀ t : ↥(e i), a x t.val.1 = t.val.2
  have m (i) : Measurable (matchAt i) :=
    Measurable.forall fun t : ↥(e i) =>
      ((measurable_pi_apply t.val.1).comp ma).eq measurable_const
  let P (x : X) (i : ℕ) := matchAt i x ∧
    ∀ y, R x y → matchAt i y → x = y
  have ex (x : X) : ∃ i, P x i := by
    have splitAt (y : X) : ∃ j, a y j = a x j → x = y := by
      by_cases q : x = y
      · exact ⟨0,fun _ => q⟩
      by_contra! h
      exact q (inj (funext fun i => (h i).1.symm))
    choose j hj using splitAt
    let F := (G.finite x).toFinset.image fun y => (j y,a x (j y))
    obtain ⟨i,hi⟩ := he F
    refine ⟨i,fun t => ?_,fun y hy b => ?_⟩
    · obtain ⟨v,hv⟩ := t
      rw [hi] at hv
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
      rfl
    · have ok : (j y,a x (j y)) ∈ e i := by
        rw [hi]
        exact Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hy)
      exact hj y (b ⟨_,ok⟩)
  have borel (i) : MeasurableSet {x | P x i} := by
    exact ((m i).and (forallNeighbors G
      (p := fun x y => matchAt i y → x = y)
      (((m i).comp measurable_snd).imp (measurable_fst.eq measurable_snd)))).setOf
  refine ⟨fun x => Nat.find (ex x),measurable_find ex borel,fun x y w h => ?_⟩
  apply (Nat.find_spec (ex x)).2 y w
  change Nat.find (ex x) = Nat.find (ex y) at h
  rw [h]
  exact (Nat.find_spec (ex y)).1

theorem coloring (G : LocallyFinite R) (sym : ∀ x y, R x y → R y x)
    (M : ℕ) (bound : ∀ x, {y | R x y}.ncard ≤ M) :
    ∃ u : X → ℕ, Measurable u ∧ (∀ x, u x ≤ M) ∧
      ∀ x y, R x y → u x = u y → x = y := by
  obtain ⟨r,mr,indep⟩ := colors G
  let Y := {f : X → ℕ // Measurable f}
  have step (n' : ℕ) (f : Y) : ∃ w : Y,
      (∀ x, r x ≠ n' → w.val x = f.val x) ∧
      ∀ x, r x = n' → w.val x ≤ M ∧ ∀ y, R x y → w.val x ≠ f.val y := by
    let ok (x : X) (i : ℕ) := i ≤ M ∧ ∀ y, R x y → i ≠ f.val y
    have b (i) : MeasurableSet {x | ok x i} := by
      exact ((measurable_const (a := i ≤ M)).and (forallNeighbors G
        (p := fun _ y => i ≠ f.val y)
        (measurable_const.eq (f.prop.comp measurable_snd)).not)).setOf
    have ex (x) : ∃ i, ok x i := by
      let L := (G.finite x).toFinset.image f.val
      have size : L.card ≤ M := Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ (G.finite x)]; exact bound x)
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
  have avoid (x y : X) (w : R x y) (lt : r y < r x) : u x ≠ u y := by
    rw [← stay _ _ lt]
    exact ((hn (r x) (f (r x))).2 x rfl).2 y w
  have mu : Measurable u := (measurable_from_prod_countable_right
    (f := fun z : ℕ × X => (f (z.1+1)).val z.2)
    (fun i => (f (i+1)).prop)).comp (mr.prodMk measurable_id)
  refine ⟨u,mu,fun x => ((hn (r x) (f (r x))).2 x rfl).1,?_⟩
  intro x y w eq
  rcases lt_trichotomy (r x) (r y) with lt|e|lt
  · exact (avoid _ _ (sym x y w) lt eq.symm).elim
  · exact indep x y w e
  · exact (avoid _ _ w lt eq).elim

end SubexponentialRanks
