import FOne.PatchFiber

/-! # Choosing the local cell updates by finite observations -/

set_option autoImplicit false
noncomputable section
open scoped Classical

universe u v

namespace FOne.Patch

/-- Values returned by one finite cell step. -/
structure Update (I : Type u) (m : ℕ) where
  u : I → Vec m
  r : I → Vec m
  a : I → I → Vec m

section Local
variable {I : Type u} {W : Type v} [MeasurableSpace W] {m : ℕ}

/-- All conditions on an update depend on finite local data. -/
structure Works (n : ℕ) (P : ℝ) (b : ℕ) (s : ℝ)
    (N : I → Finset I) (E : I → Vec m) (bd : I → Prop) (A : I → Tests m)
    (U R : I → Vec m) (a : I → I → Vec m) (o : Update I m) : Prop where
  skew : Skew o.a
  box : ∀ i k, 0 ≤ o.u i k ∧ o.u i k ≤ Real.pi
  fixed : ∀ i, bd i → o.u i = U i
  bound : ∀ i, cost n P N E A o.u o.r o.a i ≤
    max (cost n P N E A U R a i) (trigger P m) - s * levy b (bd i) + s / 4

theorem obs_works (n : ℕ) (P : ℝ) (b : ℕ) (s : ℝ)
    {N : W → I → Finset I} {E : W → I → Vec m} {bd : W → I → Prop} {A : W → I → Tests m}
    {U R : W → I → Vec m} {a : W → I → I → Vec m}
    (hN : FinObs N) (hE : FinObs E) (hbd : FinObs bd) (hA : FinObs A)
    (hU : FinObs U) (hR : FinObs R) (ha : FinObs a) :
    FinObs (fun w => Works n P b s (N w) (E w) (bd w) (A w) (U w) (R w) (a w)) := by
  have h₁ := obs_map (Works (m := m) n P b s) hN
  have h₂ := obs_app (obs_app (obs_app h₁ hE) hbd) hA
  exact obs_app (obs_app (obs_app h₂ hU) hR) ha

end Local

namespace Labels
variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S F : Finset G} {z : X → X} {n m b : ℕ} {P s : ℝ}
    (t : Labels F z)

/-- Specialize the finite problem to the indices at center `w`. -/
abbrev valid (n : ℕ) (P : ℝ) (b : ℕ) (s : ℝ) (S : Finset G)
    (A : X → Tests m) (U R : X → Vec m) (a : X → X → Vec m) (w : X) :
    Update ↥F m → Prop :=
  Works n P b s (t.neighbors S w) (fun i => exterior S z P U a (point w i))
    (fun i => border S z (point w i)) (fun i => A (point w i))
    (fun i => U (point w i)) (fun i => R (point w i)) (coeff S a w)

/-- Solve every observed finite problem, using one common choice of update
for any centers with identical data. The index type is in the universe of `G`. -/
theorem local_updates [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ Real.exp P) (hc : CellStep.{u} n m P b)
    {A : X → Tests m} (hA : ∀ i b, MeasurableSet {x | A x i b}) (hz : Measurable z)
    {U R : X → Vec m} {a : X → X → Vec m} (hfield : Field S U R a)
    (hcost : ∀ x, total n P S A U R a x ≤ P * m) (hpos : 0 < s)
    (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P)) :
    ∃ o : X → Update ↥F m, FinObs o ∧ ∀ w, t.valid n P b s S A U R a w (o w) := by
  apply obs_choose
  · apply obs_works
    · exact t.obs_neighbors hm S
    · exact obs_pi fun i => obs_pre (obs_exterior hm hz P hfield) (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre (obs_prop (measurable_border hm S hz)) (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre (obs_tests hA) (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre hfield.mu (hm i.val⁻¹)
    · exact obs_pi fun i => obs_pre hfield.mr (hm i.val⁻¹)
    · exact obs_coeff hm hfield.ma
  · intro w
    obtain ⟨u', r', a', hsk, hbox, hfix, hbound⟩ :=
      hc (t.neighbors S w) (fun i => exterior S z P U a (point w i))
        (fun i => border S z (point w i)) (fun i => A (point w i))
        (fun i => U (point w i)) (fun i => R (point w i)) (coeff S a w)
        s (t.cell hs hd U a w) (coeff_skew hs hfield.skew w)
        (fun i => hfield.box (point w i))
        (fun i => (t.old_cost hs n P A U R a w i).1.trans (hcost _)) hpos hsize
    exact ⟨⟨u', r', a'⟩, hsk, hbox, hfix, hbound⟩

end Labels
end FOne.Patch
