import LampDimension.HorizontalCut

/-! # §4.3. Borel labels with finite fibers for the two colors -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli
namespace Plan
variable {m r : ℕ} {X : Type} [MulAction W X] [MeasurableSpace X]
    {x y z : X} {i : palette m}
namespace Tone
variable {L : Plan m r X} (t : Tone L)

variable [MeasurableConstSMul W X]

theorem witness :
    ∃ f : X → X, Measurable f ∧ ∀ x, f x ∈ (L.p (t.level x) (t.c x)).A ∧
      Near m (r+cost r (t.level x)) x (f x) := by
  choose a b h using fun n i =>
    choose_near (box m (r+cost r n)) (L.p n i).borel
  refine ⟨fun x => a (t.level x) (t.c x) x,vary t.m_level
    (f := fun n x => a n (t.c x) x) (fun n => vary t.test (b n)),fun x => ?_⟩
  obtain ⟨y,hy,g,hg,e⟩ := t.near_patch x
  exact h (t.level x) (t.c x) x ⟨g,hg,by rw [e];exact hy⟩

def radius (r n : ℕ) := r+cost r n+reach (scale r n)

theorem origin :
    ∃ f : X → X, Measurable f ∧ (∀ x, Near m (radius r (t.level x)) x (f x)) ∧
      ∀ x y, Near m r x y → (t.red x ↔ t.red y) → f x = f y := by
  obtain ⟨u,b,h⟩ := t.witness
  let f (x : X) := (L.p (t.level x) (t.c x)).p (u x)
  have mf : Measurable f := vary t.m_level (f := fun n x => (L.p n (t.c x)).p (u x))
    (fun n => vary t.test (f := fun i x => (L.p n i).p (u x))
      (fun i => (L.p n i).mp.comp b))
  refine ⟨f,mf,fun x => chain (h x).2 ((L.p _ _).close _ (h x).1),fun x y e a => ?_⟩
  have n := t.level_eq e a
  have i := t.same (widen (by omega) e)
  have hy := h y
  rw [← n,← i] at hy
  unfold f
  rw [← n,← i]
  exact (L.p _ _).same _ (h x).1 _ hy.1
    (widen (by unfold scale;omega) (chain (back (h x).2) (chain e hy.2)))

include t in
theorem labels :
    ∃ f : X → Bool × ℕ × X, Measurable f ∧
      (∀ x y, f x = f y → Near m (radius r (f x).2.1 + radius r (f x).2.1) x y) ∧
      ∀ x y, Near m r x y → (f x).1 = (f y).1 → f x = f y := by
  obtain ⟨u,b,h,s⟩ := t.origin
  let c (x) := decide (t.red x)
  have mc : Measurable c := (measurable_of_countable (fun p : Prop => decide p)).comp t.m_red
  let f (x : X) := (c x,t.level x,u x)
  refine ⟨f,mc.prodMk (t.m_level.prodMk b),fun x y e => ?_,fun x y e a => ?_⟩
  · have n : t.level x = t.level y := congrArg (fun p => p.2.1) e
    have eq : u x = u y := congrArg (fun p => p.2.2) e
    have hy := h y
    rw [← n,← eq] at hy
    exact chain (h x) (back hy)
  have d : t.red x ↔ t.red y := decide_eq_decide.mp a
  exact Prod.ext a (Prod.ext (t.level_eq e d) (s _ _ e d))

end Tone
end Plan
end LampDimension.Horizontal
