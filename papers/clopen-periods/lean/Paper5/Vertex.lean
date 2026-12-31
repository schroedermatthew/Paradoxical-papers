import Paper5.Ends

/-!
# Vertex equations and periods (§5)

At a vertex there is a finite set of possible incoming and outgoing
edges. The first calculation is local, with absent edges removed.
For a closed collection of layers, list the possible edges by their
initial layer, terminal layer and displacement. Bits on absent edges
are zero. Each translated incoming sum cancels the outgoing sum in
coinvariants, *before* division by the number of layers.
-/

noncomputable section
namespace Paper5.Forest
open Classical

/-- The bit equation (8) is equivalent to having a single outgoing
edge after reorientation. Counts are over the present edges. -/
theorem vertex {I J : Type*} [Fintype I] [Fintype J]
    (outBit : I → Bool) (inBit : J → Bool) (r : ℤ) (hr : Fintype.card I = r + 1) :
    ((∑ i, ((outBit i).toNat : ℤ)) - (∑ j, ((inBit j).toNat : ℤ)) = r) ↔
    ((∑ i, ((!(outBit i)).toNat : ℤ)) + (∑ j, ((inBit j).toNat : ℤ)) = 1) := by
  have h : (∑ i, ((outBit i).toNat : ℤ)) + (∑ i, ((!(outBit i)).toNat : ℤ)) =
      Fintype.card I := by
    rw [← Finset.sum_add_distrib]
    have eq (b : Bool) : (b.toNat : ℤ) + (!b).toNat = 1 := by cases b <;> decide
    simp [eq]
  omega

variable {Γ Z : Type*} [Group Γ] [TopologicalSpace Z] [MulAction Γ Z]
  [ContinuousConstSMul Γ Z] {k : ℕ}

/-- A finite list of possible edge orbits and their continuous bits
restricted to the identity layers. This form also permits integer flows. -/
def Equations (Γ Z : Type*) [Group Γ] [TopologicalSpace Z] [MulAction Γ Z]
    [ContinuousConstSMul Γ Z] (n k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s t : I → Fin n) (δ : I → Γ) (p : I → C(Z, ℤ)),
    ∀ i : Fin n, ∀ z : Z,
      (∑ e, if s e = i then p e z else 0) -
      (∑ e, if t e = i then p e (δ e • z) else 0) = (k : ℤ)

/-- Equation (9). -/
theorem Equations.upper {n : ℕ} (h : Equations Γ Z n k) : period Γ Z ∣ n*k := by
  obtain ⟨I,_,s,t,δ,p,he⟩ := h
  apply (period_dvd_nat Γ Z _).mpr
  have eq : (n*k) • (1 : C(Z, ℤ)) = ∑ e, (p e - pull (δ e) (p e)) := by
    ext z
    have aux := congrArg (fun f : Fin n → ℤ => ∑ i, f i) (funext fun i => he i z)
    rw [Finset.sum_sub_distrib,Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Fin n))] at aux
    simp [sum_apply,Finset.sum_sub_distrib] at aux ⊢
    exact aux.symm
  rw [eq]
  exact AddSubgroup.sum_mem _ fun i _ => sub_pull_mem _ _

theorem upper_coprime {a b : ℕ} (ha : Equations Γ Z a k) (hb : Equations Γ Z b k)
    (hc : a.Coprime b) : period Γ Z ∣ k := by
  have h := Nat.dvd_gcd ha.upper hb.upper
  rwa [Nat.gcd_mul_right,hc.gcd_eq_one, one_mul] at h

/-- The finite-period calculation in §8.4. The hypothesis on the
period itself is the one instance of Lemma 7 needed after projection
and removal of the integer-charge factors. -/
theorem period_of_descent {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Γ X] [MulAction Γ Y] [CompactSpace X] [CompactSpace Y] [Fintype L]
    [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y] [Nonempty Y]
    (hm : Mixing Γ Y) (μ : Charge Γ X ℤ) (hy : period Γ Y = 0)
    (hu : period Γ Z ∣ k) (hd : Descended Γ X Y L k (period Γ Z)) :
    period Γ Z = k :=
  Nat.dvd_antisymm hu (Int.natCast_dvd_natCast.mp (dvd_of_descent hm μ hy hd))

end Paper5.Forest
