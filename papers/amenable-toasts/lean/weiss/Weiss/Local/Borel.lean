/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import Weiss.Local.Probability

/-! # Borel tests, finite choices, and conditional scores -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] {d : ℕ}

theorem measurable_select [Nonempty Ω] {p : X → Ω → Prop}
    (hp : ∀ b, MeasurableSet {x | p x b}) (h : ∀ x, ∃ b, p x b) :
    ∃ w : X → Ω, Measurable w ∧ ∀ x, p x (w x) := by
  let choose (q : Ω → Prop) := if hq : ∃ b, q b then hq.choose else Classical.arbitrary Ω
  have hm : Measurable p := Measurable.of_eval fun b => measurableSet_setOfPred.mp (hp b)
  refine ⟨fun x => choose (p x), (measurable_of_countable choose).comp hm, fun x => ?_⟩
  simp only [choose, dif_pos (h x)]
  exact (h x).choose_spec

theorem measurable_active {c : X → Fin d} (hc : Measurable c) (k : ℕ) :
    MeasurableSet {x | (c x).val = k} :=
  ((Set.to_countable {j : Fin d | j.val = k}).measurableSet).preimage hc

omit [Fintype Ω] in
theorem measurable_paint {c : X → Fin d} (hc : Measurable c) (k : ℕ)
    {f w : X → Ω} (hf : Measurable f) (hw : Measurable w) : Measurable (paint c k f w) :=
  Measurable.ite (measurable_active hc k) hw hf

omit [Fintype Ω] in
theorem measurable_trial {c : X → Fin d} (hc : Measurable c) (k : ℕ)
    {f : X → Ω} (hf : Measurable f) (σ : Fin d → Ω) : Measurable (trial c k f σ) :=
  Measurable.ite (((Set.to_countable {j : Fin d | j.val < k}).measurableSet).preimage hc)
    hf ((measurable_of_countable σ).comp hc)

/-- Input required to observe a local test on varying assignments. -/
structure Tests (T : Finset G) (bad : X → (G → Ω) → Prop) : Prop where
  move : ∀ g : G, Measurable (fun x : X => g • x)
  fixed : ∀ u, MeasurableSet {x | bad x u}
  localize : ∀ x u v, (∀ g ∈ T, u g = v g) → (bad x u ↔ bad x v)

namespace Tests

variable [Nonempty Ω] [MeasurableSingletonClass Ω]
    {T : Finset G} {bad : X → (G → Ω) → Prop} (h : Tests T bad)
    {c : X → Fin d} {f : X → Ω}

include h

theorem eval (hf : Measurable f) :
    MeasurableSet {x | bad x (fun g => f (g • x))} := by
  let u (a : ↥T → Ω) (g : G) := if hg : g ∈ T then a ⟨g, hg⟩ else Classical.arbitrary Ω
  let r (x : X) (g : ↥T) := f (g.val • x)
  have hr : Measurable r := Measurable.of_eval fun g => hf.comp (h.move g.val)
  have e : {x | bad x (fun g => f (g • x))} =
      ⋃ a, {x | r x = a} ∩ {x | bad x (u a)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    have hi := h.localize x (fun g => f (g • x)) (u (r x)) fun g hg => by simp [u, r, hg]
    exact ⟨fun hx => ⟨r x, rfl, hi.mp hx⟩, fun ⟨_, he, hh⟩ => hi.mpr (he.symm ▸ hh)⟩
  rw [e]
  exact MeasurableSet.iUnion fun a => (hr (measurableSet_singleton a)).inter (h.fixed _)

theorem measurable_chance (hc : Measurable c) (k : ℕ) (hf : Measurable f) :
    Measurable (chance bad c k f) := by
  unfold chance
  refine Measurable.div (Finset.measurable_fun_sum _ fun σ _ => ?_) measurable_const
  exact Measurable.ite (h.eval (measurable_trial hc k hf σ)) measurable_const measurable_const

theorem measurable_ratio (hc : Measurable c) (k : ℕ) (hf : Measurable f) (b : Ω) :
    Measurable (ratio bad c k f b) := by
  have hp := h.measurable_chance hc k hf
  exact Measurable.ite (measurableSet_eq_fun hp measurable_const) measurable_const
    ((h.measurable_chance hc (k+1) (measurable_paint hc k hf
      (measurable_const (a := b)))).div hp)

end Tests
end Weiss.Local
