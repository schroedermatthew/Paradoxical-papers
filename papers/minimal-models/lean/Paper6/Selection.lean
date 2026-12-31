import Paper6.Lifted

/-! # The actual choice of the first eligible edges (§10.2)
The input consists of the activity indicator and the residuals, after
prescribed edges have been set. No preselected forest is an input. -/
noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Grove Paper6.Ray Topology Filter
variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {K : C → ℕ} [∀ c, NeZero (K c)]
  {m h q : ℕ} (d : Basis Γ m)

def cycle (K : C → ℕ) : Equiv.Perm (Layers K) :=
  Equiv.sigmaCongrRight fun _ => Equiv.addRight 1

def eligible (I : C → C(X,ℤ)) (x : X) (c : C) : Finset (Index m) :=
  univ.filter fun j => I c ((d.pos j)⁻¹ • x) = 1

structure Residual (X : Type) [TopologicalSpace X] [MulAction Γ X]
    (d : Basis Γ m) (K : C → ℕ) (h q : ℕ) where
  I : C → C(X,ℤ)
  r : Layers K → C(X,ℤ)
  p : C → ℤ
  copy : ∀ c, p c = q ∨ p c = (q:ℤ)+1
  size : q = 2*h+4
  room : q+2*h+4 ≤ m+3
  holes : ∀ x c, I c x = 1 → (univ \ eligible d I x c).card ≤ h
  off : ∀ x l, I l.1 x ≠ 1 → r l x = 0
  lower : ∀ x l, I l.1 x = 1 → p l.1 - h ≤ r l x
  upper : ∀ x l, I l.1 x = 1 → r l x ≤ p l.1 + h

namespace Residual
variable {d} (R : Residual X d K h q)

def choose (x : X) (l : Layers K) : Finset (Index m) :=
  if R.I l.1 x = 1 then pick (eligible d R.I x l.1) ((R.r l x).toNat+1) else ∅

omit [ContinuousConstSMul Γ X] [∀ c, NeZero (K c)] in
theorem spec (x : X) (l : Layers K) (ha : R.I l.1 x = 1) :
    R.choose x l ⊆ eligible d R.I x l.1 ∧
    (R.choose x l).card = (R.r l x).toNat+1 ∧ 2 ≤ (R.choose x l).card ∧
    ∃ s : Finset (Fin (q+1)), q+1-h ≤ s.card ∧
      ∀ j ∈ s, earlyIndex (show q+1 ≤ m+3 by have := R.room; omega) j ∈ R.choose x l := by
  obtain ⟨sub,card,two,pre⟩ := retained R.size R.room (R.copy l.1) (R.lower x l ha)
    (R.upper x l ha) _ (R.holes _ _ ha)
  rw [choose,ite_eq_left ha]
  exact ⟨sub,card,card.symm ▸ two,pre⟩

omit [∀ c, NeZero (K c)] in
theorem local_choice (l : Layers K) : IsLocallyConstant fun x => R.choose x l := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have loc (f : C(X,ℤ)) := ((IsLocallyConstant.iff_continuous _).mpr f.continuous).eventually_eq x
  have all : ∀ᶠ y in 𝓝 x, ∀ j, R.I l.1 ((d.pos j)⁻¹ • y) = R.I l.1 ((d.pos j)⁻¹ • x) :=
    eventually_all.mpr fun j => loc (Paper5.pull (d.pos j)⁻¹ (R.I l.1))
  filter_upwards [loc (R.I l.1),loc (R.r l),all] with y hi hr he
  have e : eligible d R.I y l.1 = eligible d R.I x l.1 := by ext; simp [eligible,he]
  simp only [choose,hi,hr,e]

def selection : Selection X (Layers K) d (cycle K) where
  active x l := R.I l.1 x = 1
  chosen := R.choose
  lc l j := by simpa using ((R.local_choice l).comp (fun s => j ∈ s)).isClopen_fiber True
  source x l j hj := by
    by_contra off
    simp [choose,off] at hj
  target x l j hj := by
    have ha : R.I l.1 x = 1 := by
      by_contra off
      simp [choose,off] at hj
    exact (mem_filter.mp ((R.spec x l ha).1 hj)).2
  degree x l ha := (R.spec x l ha).2.2.1

variable [Fintype C]

theorem rank_eq (l : Layers K) :
    R.selection.hyp.family.rank ⟨1,l⟩ = R.r l := by
  ext x
  by_cases ha : R.I l.1 x = 1
  · rw [R.selection.rank x l ha]
    change ((R.choose x l).card : ℤ) - 1 = _
    rw [(R.spec x l ha).2.1]
    have := R.lower x l ha
    have := R.size
    rcases R.copy l.1 with e|e <;> omega
  · have off : ¬R.selection.hyp.family.active x ⟨1,l⟩ := by
      rw [R.selection.hyp.active_iff]
      change ¬R.I l.1 ((1:Γ)⁻¹ • x) = 1
      simpa
    rw [R.off x l ha,Family.rank_apply,Family.r,ite_eq_right off]

end Residual
end Paper6.Lift
