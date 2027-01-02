/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1, and with a weaker hypothesis. The README of this folder lists the changes. -/
import FOne.Base
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm

/-! # Finite menus of Borel centers for amenable actions

A right Følner set supplies one ticket per group element. Tickets with the same
orbit point are distinguished by consecutive ranks. A finite Borel coloring
lets all vertices use the same finite family of priority orders.
-/

set_option autoImplicit false
noncomputable section

open scoped Classical Pointwise
open Finset

namespace FOne
namespace Menu

/-! ## Uniform choice by a random priority order -/

abbrev Priority (D : Type*) [Fintype D] := D ≃ Fin (Fintype.card D)

section Priority
variable {D : Type*} [Fintype D] {P Q : Finset D}

def winner (hP : P.Nonempty) (p : Priority D) : D :=
  (P.exists_max_image p hP).choose

theorem winner_mem (hP : P.Nonempty) (p : Priority D) : winner hP p ∈ P :=
  (P.exists_max_image p hP).choose_spec.1

theorem le_winner (hP : P.Nonempty) (p : Priority D) {a : D} (ha : a ∈ P) :
    p a ≤ p (winner hP p) :=
  (P.exists_max_image p hP).choose_spec.2 a ha

theorem winner_eq (hP : P.Nonempty) (p : Priority D) {a : D} (ha : a ∈ P) :
    winner hP p = a ↔ ∀ t ∈ P, p t ≤ p a := by
  constructor
  · rintro rfl t ht
    exact le_winner hP p ht
  · intro h
    exact p.injective (le_antisymm (h _ (winner_mem hP p)) (le_winner hP p ha))

theorem winner_subset (hP : P.Nonempty) (hQ : Q.Nonempty) (p : Priority D)
    (h : P ⊆ Q) (hw : winner hQ p ∈ P) : winner hP p = winner hQ p :=
  (winner_eq hP p hw).2 fun _ ht => le_winner hQ p (h ht)

variable [DecidableEq D]

/-- Swapping the priorities of two present tickets exchanges their winning events. -/
theorem equal_fibers (hP : P.Nonempty) {a b : D} (ha : a ∈ P) (hb : b ∈ P) :
    (univ.filter fun p : Priority D => winner hP p = a).card =
    (univ.filter fun p : Priority D => winner hP p = b).card := by
  let swapOrder (p : Priority D) := (Equiv.swap a b).trans p
  have inv : Function.Involutive swapOrder := by
    intro p
    ext t
    simp [swapOrder]
  have hmem (t : D) (ht : t ∈ P) : Equiv.swap a b t ∈ P := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  apply card_equiv inv.toPerm
  intro p
  simp only [mem_filter, mem_univ, true_and]
  change winner hP p = a ↔ winner hP (swapOrder p) = b
  rw [winner_eq hP p ha, winner_eq hP _ hb]
  simp only [swapOrder, Equiv.trans_apply, Equiv.swap_apply_right]
  constructor
  · exact fun h t ht => h _ (hmem t ht)
  · intro h t ht
    simpa only [Equiv.swap_apply_self] using h _ (hmem t ht)

/-- Every ticket in a nonempty set wins equally often in the full list of orders. -/
theorem uniform (hP : P.Nonempty) :
    ∃ k : ℕ, Fintype.card (Priority D) = P.card * k ∧
      ∀ T ⊆ P, (univ.filter fun p : Priority D => winner hP p ∈ T).card = T.card * k := by
  let a := hP.choose
  let k := (univ.filter fun p : Priority D => winner hP p = a).card
  have count (T : Finset D) (hT : T ⊆ P) :
      (univ.filter fun p : Priority D => winner hP p ∈ T).card = T.card * k := by
    rw [← sum_card_fiberwise_eq_card_filter univ T (winner hP)]
    calc
      _ = ∑ _t ∈ T, k := sum_congr rfl fun t ht => equal_fibers hP (hT ht) hP.choose_spec
      _ = _ := by simp
  refine ⟨k, ?_, count⟩
  simpa only [winner_mem, filter_true, card_univ] using count P (Subset.refl _)

/-- If the winner on the union is common to both sets, their winners agree. -/
theorem disagreement_bound (hP : P.Nonempty) (hQ : Q.Nonempty) (m : ℕ)
    (h : m * ((P ∪ Q) \ (P ∩ Q)).card ≤ (P ∪ Q).card) :
    m * (univ.filter fun p : Priority D => winner hP p ≠ winner hQ p).card ≤
      Fintype.card (Priority D) := by
  have hU : (P ∪ Q).Nonempty := hP.mono subset_union_left
  have sub : (univ.filter fun p : Priority D => winner hP p ≠ winner hQ p) ⊆
      (univ.filter fun p : Priority D => winner hU p ∈ (P ∪ Q) \ (P ∩ Q)) := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨winner_mem hU p, ?_⟩⟩
    intro hw
    obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hw
    exact (mem_filter.mp hp).2 ((winner_subset hP hU p subset_union_left hp₁).trans
      (winner_subset hQ hU p subset_union_right hp₂).symm)
  obtain ⟨k, hk, count⟩ := uniform hU
  refine (Nat.mul_le_mul_left m (card_le_card sub)).trans ?_
  rw [count _ sdiff_subset, ← Nat.mul_assoc, hk]
  exact Nat.mul_le_mul_right k h

end Priority

/-! ## Ranks and multiplicities -/

section Tickets
variable {I C : Type*} [Fintype C] [DecidableEq C]

/-- A color occurring `k` times receives ranks `0, ..., k-1`, up to the cap `n`. -/
def tickets (n : ℕ) (A : Finset I) (c : I → C) : Finset (C × Fin n) :=
  univ.filter fun t => t.2.val < (A.filter fun i => c i = t.1).card

theorem mem_tickets {n : ℕ} {A : Finset I} {c : I → C} {t : C × Fin n} :
    t ∈ tickets n A c ↔ t.2.val < (A.filter fun i => c i = t.1).card := by
  simp only [tickets, mem_filter, mem_univ, true_and]

theorem card_tickets {n : ℕ} {A : Finset I} (h : A.card ≤ n) (c : I → C) :
    (tickets n A c).card = A.card := by
  unfold tickets
  rw [card_filter, Fintype.sum_prod_type]
  conv_rhs => rw [card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← card_filter]
  exact (Fin.card_filter_val_lt (n := n) (m := (A.filter fun i => c i = a).card)).trans
    (min_eq_right ((card_filter_le _ _).trans h))

theorem tickets_mono (n : ℕ) {A B : Finset I} (h : A ⊆ B) (c : I → C) :
    tickets n A c ⊆ tickets n B c := by
  intro t ht
  exact mem_tickets.mpr ((mem_tickets.mp ht).trans_le (card_le_card (filter_subset_filter _ h)))

/-- Restricting the color data to the finite domain leaves the tickets unchanged. -/
theorem tickets_attach (n : ℕ) (A : Finset I) (c : I → C) :
    tickets n univ (fun i : A => c i.val) = tickets n A c := by
  ext t
  rw [mem_tickets, mem_tickets]
  change t.2.val < (A.attach.filter fun i => c i.val = t.1).card ↔ _
  rw [filter_attach (fun i => c i = t.1), card_map, card_attach]

theorem tickets_image [DecidableEq I] (n : ℕ) (A : Finset I) (c : I → C)
    {f : I → I} (hf : Function.Injective f) :
    tickets n (A.image f) c = tickets n A (fun i => c (f i)) := by
  ext t
  rw [mem_tickets, mem_tickets, filter_image, card_image_of_injective _ hf]

/-- An overlap of indices gives at least as large an overlap of ranked tickets,
even when many different indices have the same color. -/
theorem tickets_boundary [DecidableEq I] {A B : Finset I} (hBA : B.card = A.card)
    (c : I → C) (m : ℕ) (h : m * 2 * (B \ A).card ≤ A.card) :
    let P := tickets A.card A c
    let Q := tickets A.card B c
    m * ((P ∪ Q) \ (P ∩ Q)).card ≤ (P ∪ Q).card := by
  intro P Q
  have hp : P.card = A.card := card_tickets le_rfl c
  have hq : Q.card = B.card := card_tickets hBA.le c
  have hi : (B ∩ A).card ≤ (P ∩ Q).card := by
    rw [← card_tickets (card_le_card (inter_subset_right (s₁ := B) (s₂ := A))) c]
    exact card_le_card (subset_inter (tickets_mono _ inter_subset_right c)
      (tickets_mono _ inter_subset_left c))
  have hdiff : ((P ∪ Q) \ (P ∩ Q)).card ≤ 2 * (B \ A).card := by
    have hadd := card_union_add_card_inter P Q
    have hsub : P ∩ Q ⊆ P ∪ Q := inter_subset_left.trans subset_union_left
    rw [card_sdiff_of_subset hsub]
    have hsplit := card_sdiff_add_card_inter B A
    omega
  calc
    _ ≤ m * (2 * (B \ A).card) := Nat.mul_le_mul_left _ hdiff
    _ ≤ A.card := by rw [← Nat.mul_assoc]; exact h
    _ = P.card := hp.symm
    _ ≤ _ := card_le_card subset_union_left

end Tickets

/-! ## Borel coloring and Borel choice of a representative -/

section Coloring
open LocalHirschHyperfinite.FiniteNeighborColoring

variable {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

/-- Color the graph of differences `b * a⁻¹` with `a, b ∈ T`. On each `T`-ball,
equal colors identify equal points, including when the action has stabilizers. -/
theorem ball_coloring (hm : ∀ g : G, Measurable (fun x : X => g • x)) (T : Finset G) :
    ∃ (d : ℕ) (c : X → Fin d), Measurable c ∧
      ∀ (x : X) (a : G), a ∈ T → ∀ b ∈ T, c (a • x) = c (b • x) → a • x = b • x := by
  let e := Fintype.equivFin (↥T × ↥T)
  let edge (i : Fin (Fintype.card (↥T × ↥T))) (x : X) :=
    ((e.symm i).1.val * (e.symm i).2.val⁻¹) • x
  have hs : Symmetric edge := by
    intro i x _
    refine ⟨e (e.symm i).swap, ?_⟩
    simp [edge, mul_smul]
  obtain ⟨c, hc, hproper⟩ := exists_borel_greedy_coloring edge (fun i => hm _) hs
  refine ⟨_, c, hc, ?_⟩
  intro x a ha b hb heq
  let i := e (⟨b, hb⟩, ⟨a, ha⟩)
  have hstep : edge i (a • x) = b • x := by simp [edge, i, mul_smul]
  by_contra hne
  apply hproper i (a • x)
  · rw [hstep]
    exact Ne.symm hne
  · rw [hstep]
    exact heq

end Coloring

section Choice
variable {G X : Type*} {F : Finset G} {d : ℕ}

theorem row_nonempty (hF : F.Nonempty) (u : ↥F → Fin d) :
    (tickets F.card univ u).Nonempty := by
  have h : (univ : Finset ↥F).card = F.card := by simp
  rw [← card_pos, card_tickets h.le u, h]
  exact card_pos.mpr hF

/-- Once the winner is known, any group element of the winning color will do. -/
theorem exists_move (hF : F.Nonempty) (u : ↥F → Fin d)
    (p : Priority (Fin d × Fin F.card)) :
    ∃ g : ↥F, u g = (winner (row_nonempty hF u) p).1 := by
  have h := mem_tickets.mp (winner_mem (row_nonempty hF u) p)
  obtain ⟨g, hg⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt h)
  exact ⟨g, (mem_filter.mp hg).2⟩

def move (hF : F.Nonempty) (u : ↥F → Fin d)
    (p : Priority (Fin d × Fin F.card)) : ↥F :=
  (exists_move hF u p).choose

theorem move_color (hF : F.Nonempty) (u : ↥F → Fin d)
    (p : Priority (Fin d × Fin F.card)) :
    u (move hF u p) = (winner (row_nonempty hF u) p).1 :=
  (exists_move hF u p).choose_spec

variable [Group G] [MulAction G X]

def row (F : Finset G) (c : X → Fin d) (x : X) (g : ↥F) : Fin d := c (g.val • x)

def center (hF : F.Nonempty) (c : X → Fin d) (x : X)
    (p : Priority (Fin d × Fin F.card)) : X :=
  (move hF (row F c x) p).val • x

theorem measurable_center [MeasurableSpace X] (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hF : F.Nonempty) {c : X → Fin d} (hc : Measurable c)
    (p : Priority (Fin d × Fin F.card)) : Measurable (fun x => center hF c x p) := by
  have hrow : Measurable (row F c) :=
    Measurable.of_eval fun g => hc.comp (hm g.val)
  have hselect : Measurable (fun v : (↥F → Fin d) × X => (move hF v.1 p).val • v.2) :=
    measurable_from_prod_countable_right fun u => hm (move hF u p).val
  exact hselect.comp (hrow.prodMk measurable_id)

end Choice

/-! ## Estimates for an edge and for a whole neighborhood -/

section Bounds
variable {G X : Type*} [Group G] [MulAction G X] {F : Finset G} {d : ℕ}

/-- At `s • x` the same ticket calculation can be made at `x` using the
right translate of `F`. -/
theorem tickets_translate (F : Finset G) (c : X → Fin d) (x : X) (s : G) :
    tickets F.card univ (row F c (s • x)) =
      tickets F.card (F.image (· * s)) (fun g => c (g • x)) := by
  rw [tickets_image _ _ _ (mul_left_injective s)]
  simp only [mul_smul]
  exact tickets_attach _ _ (fun g => c (g • s • x))

theorem edge_bound (hF : F.Nonempty) (c : X → Fin d) (x : X) (s : G) (m : ℕ)
    (h : m * 2 * ((F.image (· * s)) \ F).card ≤ F.card)
    (hcol : ∀ a ∈ F, ∀ b ∈ F, c (a • x) = c (b • s • x) → a • x = b • s • x) :
    m * (univ.filter fun p => center hF c x p ≠ center hF c (s • x) p).card ≤
      Fintype.card (Priority (Fin d × Fin F.card)) := by
  have bound := disagreement_bound (row_nonempty hF (row F c x))
      (row_nonempty hF (row F c (s • x))) m (by
    have ht : tickets F.card univ (row F c x) =
        tickets F.card F (fun g => c (g • x)) :=
      tickets_attach _ _ (fun g => c (g • x))
    rw [ht, tickets_translate]
    exact tickets_boundary (card_image_of_injective F (mul_left_injective s)) _ m h)
  refine (Nat.mul_le_mul_left m (card_le_card ?_)).trans bound
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hw
  apply (mem_filter.mp hp).2
  apply hcol _ (move hF (row F c x) p).property _ (move hF (row F c (s • x)) p).property
  exact (move_color hF (row F c x) p).trans
    ((congrArg Prod.fst hw).trans (move_color hF (row F c (s • x)) p).symm)

/-- A finite union bound, with integer counts until the final conversion to reals. -/
theorem neighborhood_bound {I : Type*} [Fintype I] (S : Finset G) (hs : S.Nonempty)
    (b : ℕ) (z : X → I → X) (x : X)
    (h : ∀ s ∈ S, S.card * b * (univ.filter fun i => z x i ≠ z (s • x) i).card ≤
      Fintype.card I) :
    b * (univ.filter fun i => ∃ y, Adj S x y ∧ z x i ≠ z y i).card ≤ Fintype.card I := by
  let bad (s : G) := univ.filter fun i => z x i ≠ z (s • x) i
  have sub : (univ.filter fun i => ∃ y, Adj S x y ∧ z x i ≠ z y i) ⊆ S.biUnion bad := by
    intro i hi
    obtain ⟨y, ⟨s, hs, rfl⟩, hne⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hs)
  rw [← Nat.mul_assoc]
  calc
    _ ≤ S.card * b * ∑ s ∈ S, (bad s).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ s ∈ S, S.card * b * (bad s).card := mul_sum _ _ _
    _ ≤ ∑ _s ∈ S, Fintype.card I := sum_le_sum h
    _ = _ := by simp

end Bounds

end Menu

open Menu

/-- An action of an amenable group has finite lists of Borel center maps. -/
theorem centers_of_amenable {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Amenable G) :
    Centers G X := by
  intro S hs b
  obtain ⟨F, hF, hfol⟩ := ha S (S.card * b * 2)
  obtain ⟨d, c, hc, hcol⟩ := ball_coloring hm (F * S)
  let I := Priority (Fin d × Fin F.card)
  let e := (Fintype.equivFin I).symm
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨Fintype.equivFin _⟩
  refine ⟨Fintype.card I, hn, F, fun x i => center hF c x (e i),
    fun i => measurable_center hm hF hc (e i), ?_, ?_⟩
  · intro x i
    exact ⟨_, (move hF (row F c x) (e i)).property, rfl⟩
  · intro x
    let bad (p : I) := ∃ y, Adj S x y ∧ center hF c x p ≠ center hF c y p
    have hb : b * (univ.filter bad).card ≤ Fintype.card I := by
      apply neighborhood_bound S ⟨1, hs.1⟩ b (center hF c) x
      intro s hS
      apply edge_bound hF c x s _ (hfol s hS)
      intro a ha' t ht heq
      rw [← mul_smul] at heq ⊢
      exact hcol x a (mem_mul.mpr ⟨a, ha', 1, hs.1, mul_one _⟩)
        (t * s) (mem_mul.mpr ⟨t, ht, s, hS, rfl⟩) heq
    have he : (univ.filter fun i => bad (e i)).card = (univ.filter bad).card :=
      card_equiv e fun i => by simp
    change (b : ℝ) * (∑ i, ind (bad (e i))) ≤ (Fintype.card I : ℝ)
    unfold ind
    rw [sum_boole, he, ← Nat.cast_mul]
    exact Nat.cast_le.mpr hb

/-- For any prescribed reciprocal error, a finite list of Borel center maps
whose centers agree throughout the closed `S`-ball for all but that fraction
of indices at each point. All displacements lie in a single finite set. -/
theorem denseCenters {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (_ : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X)
    (S : Finset G) (hs : SymmMoves S) (b : ℕ) :
    ∃ (n : ℕ) (_ : 0 < n) (F : Finset G) (z : X → Fin n → X),
      (∀ i, Measurable (fun x => z x i)) ∧
      (∀ x i, Adj F x (z x i)) ∧
      ∀ x, (b : ℝ) * (∑ i, ind (∃ y, Adj S x y ∧ z x i ≠ z y i)) ≤ n := ha S hs b

/-- Restrict each center map to the Borel set where it agrees with all its
neighbors. At every point at least half of the orders survive. -/
theorem hasMenu {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X)
    (S : Finset G) (hs : SymmMoves S) : HasMenu S X := by
  obtain ⟨n, hn, F, z, hmz, hadj, hd⟩ := denseCenters hm ha S hs 2
  let bad (x : X) (i : Fin n) := ∃ y, Adj S x y ∧ z x i ≠ z y i
  refine ⟨n, hn, F, fun x i => ¬ bad x i, z, ?_, hmz, fun x i _ => hadj x i, ?_, ?_⟩
  · intro i
    have he : {x | ¬ bad x i} = ⋂ s ∈ S, {x | z x i = z (s • x) i} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hx s hS
        by_contra hne
        exact hx ⟨s • x, ⟨s, hS, rfl⟩, hne⟩
      · rintro h ⟨y, ⟨s, hS, rfl⟩, hne⟩
        exact hne (h s hS)
    rw [he]
    exact S.measurableSet_biInter fun s _ => measurableSet_eq_fun (hmz i) ((hmz i).comp (hm s))
  · intro x y hxy i hx _
    by_contra hne
    exact hx ⟨y, hxy, hne⟩
  · intro x
    have hbad : (2 : ℝ) * (∑ i, ind (bad x i)) ≤ n := by
      simpa only [Nat.cast_ofNat] using hd x
    have hsum : (∑ i, ind (bad x i)) + (∑ i, ind (¬ bad x i)) = (n : ℝ) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : Fin n, (1 : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          by_cases h : bad x i <;> simp [ind, h]
        _ = _ := by simp
    linarith

end FOne
