import Paper11.NameLoads
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Paper 11: a perfect matching of one component through a given edge (remark at the end of Section 12)

In a forest without leaves we work outwards from a vertex with a chosen edge. A vertex that is already paired to its parent uses no child. Every other vertex chooses one child. The rule gives
a perfect matching of the component. We put the load `d` on its edges and zero on the others in the component, and leave unit loads elsewhere.
-/

namespace Paper11

open Set Paper3

namespace Sys

variable {I X : Type*} {M : Sys I X}

/-- The vertex `y` is the end of the reduced walk from `x₀` whose last step is the head of `w`. -/
def Ends (M : Sys I X) (x₀ : X) (w : List I) (y : X) : Prop := Red w ∧ M.Ok w.reverse x₀ ∧ M.go w.reverse x₀ = y

theorem ends_nil {x₀ : X} : M.Ends x₀ [] x₀ := ⟨red_nil, trivial, rfl⟩

/-- In a forest the reduced walk to a vertex is unique. -/
theorem Ends.unique (hF : M.Forest) {x₀ : X} : ∀ {w w' : List I} {y : X}, M.Ends x₀ w y → M.Ends x₀ w' y → w = w' := by
  -- a closed reduced walk is empty
  have h0 : ∀ {w : List I}, M.Ends x₀ w x₀ → w = [] := fun {w} h => by
    by_contra hne
    exact hF w.reverse (fun h' => hne (List.reverse_eq_nil_iff.1 h')) h.1.reverse x₀ h.2.1 h.2.2
  intro w
  induction w with
  | nil => intro w' y h h'
           have h1 : x₀ = y := h.2.2
           subst h1
           exact (h0 h').symm
  | cons c v ih =>
    intro w' y h h'
    cases w' with
    | nil =>
      have h1 : x₀ = y := h'.2.2
      subst h1
      exact h0 h
    | cons c' v' =>
      have step : ∀ {a : I} {u : List I}, M.Ends x₀ (a :: u) y → M.Ends x₀ u (M.t a y) := fun {a u} hu => by
        obtain ⟨h1, h2, h3⟩ := hu
        rw [List.reverse_cons] at h2 h3
        refine ⟨h1.of_cons, (ok_append.1 h2).1, ?_⟩
        rw [go_append] at h3
        change M.t a (M.go u.reverse x₀) = y at h3
        rw [← h3, t_t]
      by_cases hc : c = c'
      · subst hc
        rw [ih (step h) (step h')]
      · -- the two walks close up to a reduced closed walk
        exfalso
        obtain ⟨h1, h2, h3⟩ := h
        obtain ⟨h1', h2', h3'⟩ := h'
        have h4 : Red ((c :: v).reverse ++ (c' :: v')) := by
          refine List.isChain_append.2 ⟨h1.reverse, h1', fun a ha b hb => ?_⟩
          rw [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff] at ha
          rw [List.head?_cons, Option.mem_some_iff] at hb
          rw [← ha, ← hb]; exact hc
        have h5 := ok_reverse h2'
        rw [List.reverse_reverse, h3'] at h5
        refine hF _ (by simp) h4 x₀ (ok_append.2 ⟨h2, by rw [h3]; exact h5⟩) ?_
        rw [go_append, h3, ← h3']
        have h6 := go_go_reverse (M := M) (c' :: v') x₀
        exact h6

/-- The step along an active edge goes to the parent or to a child. -/
theorem Ends.step {x₀ : X} {w : List I} {y : X} (h : M.Ends x₀ w y) {e : I} (he : y ∈ M.act e) :
    (∃ v, w = e :: v ∧ M.Ends x₀ v (M.t e y)) ∨ ((∀ v, w ≠ e :: v) ∧ M.Ends x₀ (e :: w) (M.t e y)) := by
  by_cases hw : ∃ v, w = e :: v
  · obtain ⟨v, rfl⟩ := hw
    refine Or.inl ⟨v, rfl, ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.reverse_cons] at h2 h3
    refine ⟨h1.of_cons, (ok_append.1 h2).1, ?_⟩
    rw [go_append] at h3
    change M.t e (M.go v.reverse x₀) = y at h3
    rw [← h3, t_t]
  · refine Or.inr ⟨fun v hv => hw ⟨v, hv⟩, ?_, ?_, ?_⟩
    · cases w with
      | nil => exact red_singleton
      | cons c v => exact red_cons_cons.2 ⟨fun hec => hw ⟨v, by rw [hec]⟩, h.1⟩
    · rw [List.reverse_cons]
      exact ok_append.2 ⟨h.2.1, by rw [h.2.2]; exact ⟨he, trivial⟩⟩
    · rw [List.reverse_cons, go_append, h.2.2]; rfl

section Choice

variable [DecidableEq I] (pick : I → X → I) (i₀ : I) (x₀ : X)

variable (M) in
/-- **The outward rule.** The color of the edge that the end of the walk uses: the edge to the parent if the parent uses it, and otherwise an edge to a child. -/
def rule : List I → I
  | [] => i₀
  | c :: w => if rule w = c then c else pick c (M.go (c :: w).reverse x₀)

variable {pick i₀ x₀}

/-- The rule selects an active edge. -/
theorem rule_mem (h₀ : x₀ ∈ M.act i₀) (hp : ∀ c, ∀ y ∈ M.act c, pick c y ≠ c ∧ y ∈ M.act (pick c y)) {w : List I} {y : X} (h : M.Ends x₀ w y) : y ∈ M.act (M.rule pick i₀ x₀ w) := by
  obtain ⟨-, h2, rfl⟩ := h
  cases w with
  | nil => exact h₀
  | cons c v =>
    have h3 : M.go (c :: v).reverse x₀ ∈ M.act c := by
      rw [List.reverse_cons] at h2 ⊢
      exact go_concat_mem h2
    rw [rule]
    by_cases hc : M.rule pick i₀ x₀ v = c
    · rw [ite_eq_left hc]; exact h3
    · rw [ite_eq_right hc]; exact (hp c _ h3).2

/-- Both ends of an edge that the rule selects agree. -/
theorem rule_step (h₀ : x₀ ∈ M.act i₀) (hp : ∀ c, ∀ y ∈ M.act c, pick c y ≠ c ∧ y ∈ M.act (pick c y)) {w : List I} {y : X} (h : M.Ends x₀ w y) :
    ∃ w', M.Ends x₀ w' (M.t (M.rule pick i₀ x₀ w) y) ∧ M.rule pick i₀ x₀ w' = M.rule pick i₀ x₀ w := by
  have h1 := rule_mem h₀ hp h
  rcases h.step h1 with ⟨v, h2, h3⟩ | ⟨-, h3⟩
  · -- the parent uses this edge
    refine ⟨v, h3, ?_⟩
    by_contra hne
    have h4 : M.rule pick i₀ x₀ w = pick (M.rule pick i₀ x₀ w) y := by
      have h5 : M.rule pick i₀ x₀ (M.rule pick i₀ x₀ w :: v) = pick (M.rule pick i₀ x₀ w) (M.go (M.rule pick i₀ x₀ w :: v).reverse x₀) := by
        rw [rule, ite_eq_right hne]
      rw [← h2, h.2.2] at h5
      exact h5
    exact (hp _ y h1).1 h4.symm
  · exact ⟨_, h3, by rw [rule, ite_eq_left rfl]⟩

end Choice

end Sys

open Sys

/-- **The outward choice** (remark at the end of Section 12). In a `d`-regular forest with finitely many colors and `d ≥ 2` let `x₀` be a vertex with an edge `i₀`. There is a
Borel load with all sums `d` that has the load `d` on this edge. It is the unit load outside a countable set, the component of `x₀`. -/
theorem exists_outward {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X] [MeasurableSingletonClass X] {M : Sys I X} (hF : M.Forest) {d : ℕ} (hd : 2 ≤ d)
    [∀ i, DecidablePred (· ∈ M.act i)] (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) (hm : ∀ i, MeasurableSet (M.act i)) {x₀ : X} {i₀ : I} (h₀ : x₀ ∈ M.act i₀) :
    ∃ f : I → X → ℕ, Perfect M d f ∧ (∀ i, Measurable (f i)) ∧ f i₀ x₀ = d ∧ (∀ i, i ≠ i₀ → f i x₀ = 0) ∧
      ∃ C : Set X, C.Countable ∧ ∀ y ∉ C, ∀ i, f i y = if y ∈ M.act i then 1 else 0 := by
  classical
  -- a child exists
  have hchild : ∀ c y, ∃ e, y ∈ M.act c → e ≠ c ∧ y ∈ M.act e := fun c y => by
    by_cases hy : y ∈ M.act c
    · have h1 : 1 < (Finset.univ.filter fun i => y ∈ M.act i).card := by rw [hdeg]; omega
      obtain ⟨e, he, hne⟩ := Finset.exists_mem_ne h1 c
      exact ⟨e, fun _ => ⟨hne, (Finset.mem_filter.1 he).2⟩⟩
    · exact ⟨c, fun h => (hy h).elim⟩
  choose pick hpick using hchild
  let C : Set X := {y | ∃ w, M.Ends x₀ w y}
  have hC : C.Countable := by
    refine (Set.countable_range fun w : List I => M.go w.reverse x₀).mono ?_
    rintro y ⟨w, h⟩; exact ⟨w, h.2.2⟩
  let col : X → I := fun y => if h : ∃ w, M.Ends x₀ w y then M.rule pick i₀ x₀ h.choose else i₀
  have hcol : ∀ {w y}, M.Ends x₀ w y → col y = M.rule pick i₀ x₀ w := fun {w y} h => by
    have h1 : ∃ w, M.Ends x₀ w y := ⟨w, h⟩
    rw [show col y = M.rule pick i₀ x₀ h1.choose from dite_eq_left h1, h1.choose_spec.unique hF h]
  have hmem : ∀ y ∈ C, y ∈ M.act (col y) := by
    rintro y ⟨w, h⟩; rw [hcol h]; exact rule_mem h₀ hpick h
  have hstep : ∀ y ∈ C, col (M.t (col y) y) = col y := by
    rintro y ⟨w, h⟩
    obtain ⟨w', h1, h2⟩ := rule_step h₀ hpick h
    rw [hcol h, hcol h1, h2]
  have hinv : ∀ i, ∀ y ∈ M.act i, y ∈ C → M.t i y ∈ C := by
    rintro i y hy ⟨w, h⟩
    rcases h.step hy with ⟨v, -, h1⟩ | ⟨-, h1⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  let f : I → X → ℕ := fun i y => if y ∈ C then (if i = col y then d else 0) else if y ∈ M.act i then 1 else 0
  have hfC : ∀ i, ∀ y ∈ C, f i y = if i = col y then d else 0 := fun i y hy => ite_eq_left hy
  have hfN : ∀ i, ∀ y ∉ C, f i y = if y ∈ M.act i then 1 else 0 := fun i y hy => ite_eq_right hy
  have h0C : x₀ ∈ C := ⟨[], ends_nil⟩
  have hc0 : col x₀ = i₀ := hcol ends_nil
  refine ⟨f, ⟨⟨fun i y hy => ?_, fun i y hy => ?_⟩, fun y => ?_⟩, fun i => ?_, ?_, fun i hi => ?_, C, hC, fun y hy i => hfN i y hy⟩
  · by_cases hyC : y ∈ C
    · rw [hfC i y hyC, ite_eq_right fun h : i = col y => hy (by rw [h]; exact hmem y hyC)]
    · rw [hfN i y hyC, ite_eq_right hy]
  · by_cases hyC : y ∈ C
    · rw [hfC i _ (hinv i y hy hyC), hfC i y hyC]
      have h1 : i = col (M.t i y) ↔ i = col y := by
        constructor
        · intro h
          have h2 := hstep _ (hinv i y hy hyC)
          rw [← h, t_t] at h2; exact h2.symm
        · intro h
          have h2 := hstep y hyC
          rw [← h] at h2; exact h2.symm
      by_cases h : i = col y
      · rw [ite_eq_left h, ite_eq_left (h1.2 h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.1 h')]
    · have h1 : M.t i y ∉ C := fun h => hyC (by have h2 := hinv i _ (t_mem hy) h; rwa [t_t] at h2)
      rw [hfN i _ h1, hfN i y hyC, ite_eq_left hy, ite_eq_left (t_mem hy)]
  · by_cases hyC : y ∈ C
    · rw [Finset.sum_congr rfl fun i _ => hfC i y hyC, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
    · rw [Finset.sum_congr rfl fun i _ => hfN i y hyC, ← Finset.card_filter]; exact hdeg y
  · -- the change is on a countable set
    have h1 : Measurable fun y : X => if y ∈ M.act i then 1 else 0 := Measurable.ite (hm i) measurable_const measurable_const
    refine measurable_to_countable' fun v => ?_
    have h2 : f i ⁻¹' {v} = (C ∩ f i ⁻¹' {v}) ∪ (Cᶜ ∩ (fun y : X => if y ∈ M.act i then 1 else 0) ⁻¹' {v}) := by
      ext y
      by_cases hyC : y ∈ C
      · exact ⟨fun h => Or.inl ⟨hyC, h⟩, fun h => h.elim (fun h => h.2) fun h => (h.1 hyC).elim⟩
      · refine ⟨fun h => Or.inr ⟨hyC, ?_⟩, fun h => h.elim (fun h => (hyC h.1).elim) fun h => ?_⟩
        · rw [mem_preimage, ← hfN i y hyC]; exact h
        · rw [mem_preimage, hfN i y hyC]; exact h.2
    rw [h2]
    exact (hC.mono inter_subset_left).measurableSet.union (hC.measurableSet.compl.inter (h1 (measurableSet_singleton v)))
  · rw [hfC i₀ x₀ h0C, ite_eq_left hc0.symm]
  · rw [hfC i x₀ h0C, ite_eq_right fun h => hi (h.trans hc0)]

end Paper11
