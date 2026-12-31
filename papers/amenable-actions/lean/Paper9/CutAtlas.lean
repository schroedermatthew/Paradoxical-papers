import Paper9.CutThree

/-! §3.2. Full bisection coordinates. The label at a source z is the
arrow out of z. Equal arrows imply equal endpoints. Distinct arrows
with the same endpoints need not agree. The Reiter estimate below is
the one-sided total variation bound on a finite bisection cover. -/
open Set TopologicalSpace Paper8.Fiber.Selection
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X D : Type} [Group G] [TopologicalSpace X] [MulAction G X]

structure Atlas (G X D : Type) [Group G] [TopologicalSpace X] [MulAction G X] where
  arrow : X → G → D
  localEq : ∀ g h, IsLocallyConstant (fun x => arrow x g = arrow x h)
  endpoint : ∀ {x g h}, arrow x g = arrow x h → g • x = h • x
  cancel : ∀ {x g h} (k : G), arrow x (k*g) = arrow x (k*h) ↔ arrow x g = arrow x h

namespace Atlas
variable (E : Atlas G X D) {T : Type} [Fintype T]

def wt (w : T → ℝ) (P : T → Prop) : ℝ := ∑ s, if P s then w s else 0

def Reiter (E : Atlas G X D) := ∀ (F : Finset G) (ε : ℝ), 0 < ε →
  ∃ (T : Finset G) (w : X → T → ℝ), (∀ s, Continuous (fun x => w x s)) ∧
    (∀ x s, 0 ≤ w x s) ∧ (∀ x, ∑ s, w x s = 1) ∧
    ∀ g ∈ F, ∀ x (P : T → Prop),
      wt (w x) P ≤ wt (w (g • x)) (fun t => ∃ s, P s ∧
        E.arrow (s.val⁻¹ • x) (g * s.val) = E.arrow (s.val⁻¹ • x) t.val) + ε

lemma small (w : T → ℝ) (h : ∑ s, w s = 1) (f : T → Port) :
    ∃ i, wt w (fun s => f s = i) < 3/8 := by
  by_contra! bad
  have l := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bad i)
  unfold wt at l
  rw [Finset.sum_comm] at l
  have z (s : T) : (∑ i : Port, @ite ℝ (f s = i) (Classical.propDecidable _) (w s) 0) = w s := by
    rw [Finset.sum_eq_single (f s)]
    · simp
    · exact fun i _ hi => ite_eq_right (Ne.symm hi)
    simp
  simp only [z,h] at l
  norm_num [Port] at l

lemma overlap (w v : T → ℝ) (R : T → T → Prop) (P Q : T → Prop)
    (b : ∀ s, 0 ≤ v s) (a : ∑ s, w s = 1)
    (est : ∀ U, wt w U ≤ wt v (fun t => ∃ s, U s ∧ R s t) + 1/8)
    (l : wt w P < 3/8) (r : wt v Q < 3/8) :
    ∃ s t, R s t ∧ ¬ P s ∧ ¬ Q t := by
  by_contra! bad
  have h : wt w P + wt w (fun s => ¬ P s) = 1 := by
    rw [← a]
    unfold wt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by by_cases c : P i <;> simp [c]
  have k : wt w (fun s => ¬ P s) ≤ wt v Q + 1/8 := by
    refine (est _).trans (add_le_add_left ?_ _)
    apply Finset.sum_le_sum
    intro t _
    split
    · next e =>
      obtain ⟨s,ns,d⟩ := e
      rw [ite_eq_left (bad s t d ns)]
    split
    · exact b _
    exact le_rfl
  linarith

end Atlas
end Paper9.Cut
