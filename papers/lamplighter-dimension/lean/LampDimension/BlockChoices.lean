import LampDimension.Rates

/-! # §2. Apply the finite local lemma to the colors still to be decided -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local

variable {X L : Type} 
variable [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
  (ν : Measure L) [IsProbabilityMeasure ν] {U V B : X → Finset X}
  {A : X → (X → L) → Prop}

open ProbabilityTheory

omit [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L] in
theorem active_degree (rev : ∀ x y, y ∈ U x ↔ x ∈ V y) {N : ℕ}
    (degree : ∀ x, ((U x).biUnion V).card ≤ N)
    (c : X → ℕ) (n : ℕ) (E : Finset X) (i : ↥E) :
    (neighbors (fun j : ↥E => active U c n j.val) i).card ≤ N := by
  refine le_trans ?_ (degree i.val)
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro j hj
  have d := (Finset.mem_filter.mp hj).2
  obtain ⟨y,a,b⟩ := Finset.not_disjoint_iff.mp d
  exact Finset.mem_biUnion.mpr
    ⟨y,(Finset.mem_filter.mp a).1,(rev _ y).mp (Finset.mem_filter.mp b).1⟩

/-- Simultaneous control for any finite list of tests. We will take
exactly the list of events reading some label of the block. -/
theorem finite_choices (rev : ∀ x y, y ∈ U x ↔ x ∈ V y)
    (loc : ∀ x f g, EqOn f g ↑(U x) → (A x f ↔ A x g))
    {N : ℕ} (pn : 0 < N) (degree : ∀ x, ((U x).biUnion V).card ≤ N)
    (c : X → ℕ) (n : ℕ) (v : X → L) (E : Finset X) :
    ∃ a : X → L, ∀ x ∈ E, after ν A c n v x a ≤ 4*N*rate ν A c n v x := by
  let S (i : ↥E) := active U c n i.val
  let f (i : ↥E) (w : ↥(S i) → L) := after ν A c n v i.val (fill (S i) w)
  let Y (y : X) (a : X → L) := a y
  have nn (i : ↥E) : 0 ≤ f i := fun _ => rate_nn ν c _ _ _
  have e (i : ↥E) (a) : evaluate S Y f i a = after ν A c n v i.val a :=
    after_local ν c loc n v _ _ _ (fill_agrees (S i) a)
  obtain ⟨a,h⟩ := block S Y f pn (active_degree rev degree c n E)
    (independent ν X) (fun i => measurable_pi_apply _) nn
  refine ⟨a,fun x hx => ?_⟩
  have b := h ⟨x,hx⟩
  simp_rw [e,average ν c loc] at b
  exact b

end LampDimension.Local
