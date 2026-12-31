import Paper6.LiftActualCounts
import Paper6.FlowEquations
import Paper6.FlowReserved

/-! # The incident prescriptions in one copy (§§7.1, 10.2)

No continuity of the prescribed integers or of the protected set is
needed for the numerical part. The same incident count applies at the
finite stages and at their union. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {k m n ℓ h q : ℕ} [NeZero k] {d : Basis Γ m} {A : Graph Γ X n ℓ}

structure PreRow (A : Graph Γ X n ℓ) (d : Basis Γ m) (k : ℕ) [NeZero k] (q : ℕ) where
  P : Set X
  p : ℤ
  copy : p = q ∨ p = (q:ℤ)+1
  f : Fin k → Index m → X → ℤ
  a : Fin k → Fin n → X → ℤ
  boundF : ∀ i j x, |f i j x| ≤ 1
  boundA : ∀ i t x, |a i t x| ≤ 1
  loops : ∀ i t x, A.step t x = 1 → a i t x = 0
  zeroF : ∀ i j x, x ∉ P → (d.pos j)⁻¹ • x ∉ P → f i j x = 0
  zeroA : ∀ i t x, x ∉ P → A.step t x • x ∉ P → a i t x = 0
  inside : ∀ i x, x ∈ P →
    (∑ j, (f i j x - f (prev k i) j (d.pos j • x))) +
      ((∑ t, a i t x) - ∑ e ∈ A.incoming x, a i e.1 (A.source e x)) = p

namespace PreRow
variable (u : PreRow A d k q)
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}

def Counts (D : Proper S) (hs : d.S ⊆ S) (ha : ∀ s ∈ A.T, s⁻¹ ∈ S) (h : ℕ) : Prop :=
  ∀ x, Incident ((fixedCounts d D hs).combine (A.arrowCounts x D ha))
    (sitesOf (Γ := Γ) u.P x) h

def fixedDiv (i : Fin k) (x : X) :=
  ∑ j, (u.f i j x - u.f (prev k i) j (d.pos j • x))

def div (i : Fin k) (x : X) :=
  u.fixedDiv i x + ((∑ t, u.a i t x) - ∑ e ∈ A.incoming x, u.a i e.1 (A.source e x))

private theorem sum_bound {ι : Type} (s : Finset ι) (P : ι → Prop) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) (z : ∀ i ∈ s, ¬P i → f i = 0) :
    |∑ i ∈ s, f i| ≤ ((s.filter P).card : ℤ) := by
  have e : ∑ i ∈ s.filter P, f i = ∑ i ∈ s, f i :=
    sum_subset (filter_subset _ _) fun i hi hn => z i hi fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  rw [← e]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := s.filter P) (fun i hi => hf i (mem_filter.mp hi).1)


/-- Each nonzero contribution uses one of the slots counted in (14).
An incoming fixed edge uses the previous layer. An incoming arrow stays
in the same layer and is read at its own source. -/
theorem exterior (count : u.Counts D hs ha h) (i : Fin k) (x : X) (hx : x ∉ u.P) :
    |u.div i x| ≤ (h:ℤ) := by
  have b₁ := sum_bound univ (fun j => (d.pos j)⁻¹ • x ∈ u.P)
    (fun j => u.f i j x) (fun j _ => u.boundF i j x)
    (fun j _ => u.zeroF i j x hx)
  have b₂ := sum_bound univ (fun j => d.pos j • x ∈ u.P)
    (fun j => u.f (prev k i) j (d.pos j • x))
    (fun j _ => u.boundF _ j _) (fun j _ hn => u.zeroF _ j _ hn (by simpa using hx))
  have b₃ := sum_bound univ (fun t => A.step t x • x ∈ u.P)
    (fun t => u.a i t x) (fun t _ => u.boundA i t x)
    (fun t _ => u.zeroA i t x hx)
  have b₄ := sum_bound (A.incoming x) (fun e => A.source e x ∈ u.P)
    (fun e => u.a i e.1 (A.source e x)) (fun e _ => u.boundA i e.1 _)
    (fun e he hn => u.zeroA i e.1 _ hn (by
      rw [(mem_filter.mp he).2]
      simpa [Graph.source] using hx))
  rw [div,fixedDiv,sum_sub_distrib]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add b₁ b₂))
    ((abs_sub _ _).trans (add_le_add b₃ b₄))).trans
  exact_mod_cast incident_at_root d D hs A ha x (u.P) hx (count x)

variable (count : u.Counts D hs ha h) (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)

/-- The residual and available-slot estimates of §7.1, with C = 1. -/
def outside (count : u.Counts D hs ha h) (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
    (i : Fin k) : A.Exterior u.P where
  C := 1
  pos := le_rfl
  q := q
  h := h
  large := big
  blocked x hx := by
    have e := incident_at_root d D hs A ha x u.P hx (count x)
    omega
  r x := u.p - u.div i x
  inside x hx := sub_eq_zero.mpr (u.inside i x hx).symm
  outside x hx := by
    have e := abs_le.mp (u.exterior count i x hx)
    rw [abs_le,mul_one]
    rcases u.copy with hp|hp <;> omega

def prescription (i : Fin k) : Graph.Prescription (u.outside count big i) where
  fixed := u.fixedDiv i
  initial x t := u.a i t x
  target := u.p
  bound x t := u.boundA i t x
  blank x t he := u.zeroA i t x (mem_filter.mp he).2.1 (mem_filter.mp he).2.2.2
  residual _ := rfl

end PreRow
end Paper6.Lift
