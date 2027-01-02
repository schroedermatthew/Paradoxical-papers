import PolycyclicQuotients.Passage
import PolycyclicQuotients.Centers
import PolycyclicQuotients.Printed.Charts

/-! # Section 5: charts for the quotient

The group of the kernel in Section 5.1 is `π.ker`. In Section 5.2 the sets `X_j` are `Z j`, and the
center of a point `x` of the set `Z j` is `r j x • x`. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open MetabelianHyperfinite Factors
open SolvableHyperfinite.Charts (Name Valid Kernel band Span)
open scoped Classical Pointwise

/-- **Theorem 12.** The chart serves all pairs of subgroups of `Q`. -/
theorem theorem12 {Q : Type} [Group Q] [Countable Q] (H : Subgroup Q) (h : HasSeries H) :
    ∃ k, ∀ P : Finset Q, (∀ g ∈ P, g ∈ H) → ∃ R T : Finset Q,
      IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) Set.univ T :=
  ((series_iff H).mp h).charts

/-! ### Section 5.1 -/

section Passage
variable {Δ Q : Type} [Group Δ] [Group Q]

/-- The set `Σ_m` of all products `a*f` with `a ∈ A_m` and `|f| ≤ m`. -/
def SigmaM (A : Subgroup Δ) (L : ProperIntegerLength Δ) (m : ℕ) : Set Δ :=
  {g | ∃ a ∈ band A L m, ∃ f, L.len f ≤ m ∧ a*f = g}

/-- The inclusion `Σ_m Σ_m' ⊆ Σ_(m'+2m)`. -/
theorem sigma_mul (A : Subgroup Δ) [A.Normal] (L : ProperIntegerLength Δ) (m m' : ℕ) :
    SigmaM A L m * SigmaM A L m' ⊆ SigmaM A L (m'+2*m) := by
  rintro _ ⟨g,hg,h,hh,rfl⟩
  exact Span.mul hg hh

/-- A set that is bounded over `A`. -/
def BoundedOver (A : Subgroup Δ) (L : ProperIntegerLength Δ) (S : Set Δ) : Prop :=
  ∃ m, S ⊆ SigmaM A L m

/-- Finite sets are bounded over `A`, and so are subsets, unions and products of such sets. Their
images in `Q` are finite. -/
theorem bounded_over (π : Δ →* Q) (L : ProperIntegerLength Δ) :
    (∀ S : Set Δ, S.Finite → BoundedOver π.ker L S) ∧
    (∀ S S' : Set Δ, S ⊆ S' → BoundedOver π.ker L S' → BoundedOver π.ker L S) ∧
    (∀ S S' : Set Δ, BoundedOver π.ker L S → BoundedOver π.ker L S' →
      BoundedOver π.ker L (S ∪ S') ∧ BoundedOver π.ker L (S * S')) ∧
    ∀ S : Set Δ, BoundedOver π.ker L S → (π '' S).Finite := by
  let B := SolvableHyperfinite.Charts.scale (MonoidHom.id Δ) π.ker L
  exact ⟨fun _ h => B.finite h,fun _ _ h => B.sub h,fun _ _ h k => ⟨B.union h k,B.mul h k⟩,
    fun S h => SolvableHyperfinite.Charts.Span.finite_image (φ := MonoidHom.id Δ) h⟩

/-- **Lemma 13.** The new type is `none`, and the type `i` becomes `some i`. The new chart serves
the pairs `p = (L,K)` in statement 3. -/
theorem lemma13 [Countable Δ] [Countable Q] (π : Δ →* Q) (sur : Function.Surjective π)
    (tract : Tractable π.ker) (L : ProperIntegerLength Δ) {I : Type} [Finite I] {c : I → ℕ}
    {P R : I → Finset Q} {M : Set (Subgroup Q × Subgroup Q)} {T : Finset Q}
    (chart : IsChart ⊤ c P R M T) :
    ∃ C : Finset Q, ∀ m : ℕ, ∃ D ≤ π.ker, Group.FG D ∧ ∃ b : ℕ, ∀ P' : Option I → Finset Δ,
      (∀ i, ∀ g ∈ P' (some i), g ∈ SigmaM π.ker L m ∧ π g ∈ P i) →
      ∃ (R' : Option I → Finset Δ) (T' : Finset Δ),
        IsChart ⊤ (fun i : Option I => i.elim (Kernel.size π.ker D) c) P' R'
          {p | (p.2.map π,p.2.map π) ∈ M ∧ ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ p.2.map π →
            ∃ h ∈ p.1, π h = v⁻¹*w ∧ L.len h ≤ m} T' ∧
        ∀ i, (∀ g ∈ R' (some i), π g ∈ R i) ∧
          ∀ g ∈ (R' (some i))⁻¹ * R' (some i), g ∈ SigmaM π.ker L b := by
  obtain ⟨C,hC⟩ := passage sur ((tractable_iff π.ker).mp tract) L chart
  refine ⟨C,fun m => ?_⟩
  obtain ⟨D,le,fg,b,h⟩ := hC m
  exact ⟨D,le,fg,b,h⟩

end Passage

/-! ### Section 5.2 -/

/-- **`k` sets suffice for `H`**, with (10). The values of `r j` outside `Z j` do not matter. -/
def Suffice (H : Type) [Group H] (k : ℕ) : Prop :=
  ∀ P : Finset H, ∃ R : Finset H, ∀ (X : Type) [MulAction H X] (Y : Type) [Finite Y] (f : X → Y),
    ∃ (Z : Fin k → Set X) (r : Fin k → X → H), (∀ x, ∃ j, x ∈ Z j) ∧
      (∀ j, Reads H f fun x => x ∈ Z j) ∧ (∀ j, Reads H f (r j)) ∧ (∀ j, ∀ x ∈ Z j, r j x ∈ R) ∧
      ∀ j, ∀ g ∈ P, ∀ x ∈ Z j, g • x ∈ Z j → f (r j x • x) = f (r j (g • x) • g • x)

/-- The proofs use this property in the form `Central`. -/
theorem suffice_iff {H : Type} [Group H] {k : ℕ} : Suffice H k ↔ Central H k := by
  refine forall_congr' fun P => exists_congr fun R => ⟨fun h X _ Y _ f => ?_,fun h X _ Y _ f => ?_⟩
  · obtain ⟨Z,r,cov,rZ,rr,mem,eq⟩ := h X Y f
    exact ⟨fun j => ⟨fun x => x ∈ Z j,r j,rZ j,rr j,mem j,
      fun x g hg hx hy => eq j g hg x hx hy⟩,cov⟩
  · obtain ⟨p,cov⟩ := h X Y f
    exact ⟨fun j => {x | (p j).supp x},fun j => (p j).rep,cov,fun j => (p j).sr,fun j => (p j).rr,
      fun j => (p j).inList,fun j g hg x hx hy => (p j).same x g hg hx hy⟩

/-- One set suffices for a finite group. -/
theorem suffice_finite (H : Type) [Group H] [Finite H] : Suffice H 1 :=
  suffice_iff.mpr central_finite

/-- One set does not suffice for `ℤ`. Let `ℤ` act on itself by translations, and let `f x` say
whether `x` is at least `0`. Then `f` has different values at the centers of points far to the right
and far to the left. -/
theorem suffice_integers : ¬ Suffice (Multiplicative ℤ) 1 := by
  intro h
  obtain ⟨R,hR⟩ := h {Multiplicative.ofAdd 1}
  obtain ⟨Y,r,cov,-,-,mem,eq⟩ := hR (Multiplicative ℤ) Bool fun x => decide (0 ≤ x.toAdd)
  have all (x : Multiplicative ℤ) : x ∈ Y 0 := by
    obtain ⟨j,hj⟩ := cov x
    rwa [Subsingleton.elim j 0] at hj
  -- the value of `f` at the centers does not depend on the point
  let F (x : ℤ) : Bool := decide (0 ≤ (r 0 (Multiplicative.ofAdd x)).toAdd+x)
  have step (x : ℤ) : F x = F (x+1) := by
    have := eq 0 _ (Finset.mem_singleton_self _) (Multiplicative.ofAdd x) (all _) (all _)
    rw [show (Multiplicative.ofAdd 1 : Multiplicative ℤ) • (Multiplicative.ofAdd x :
      Multiplicative ℤ) = Multiplicative.ofAdd (x+1) from
        congrArg Multiplicative.ofAdd (add_comm 1 x)] at this
    exact this
  have const (x : ℤ) (n : ℕ) : F x = F (x+n) := by
    induction n with
    | zero => rw [Nat.cast_zero,add_zero]
    | succ n ih => rw [ih,step,add_assoc,Nat.cast_succ]
  -- a bound for the elements of `R`
  let b := R.sup fun g => g.toAdd.natAbs
  have bd (x : ℤ) : (r 0 (Multiplicative.ofAdd x)).toAdd.natAbs ≤ b :=
    Finset.le_sup (f := fun g : Multiplicative ℤ => g.toAdd.natAbs) (mem 0 _ (all _))
  have c := const (-(b+1 : ℕ)) (2*b+2)
  have l : F (-(b+1 : ℕ)) = false := decide_eq_false (by have := bd (-(b+1 : ℕ)); omega)
  have r : F (-(b+1 : ℕ)+(2*b+2 : ℕ)) = true :=
    decide_eq_true (by have := bd (-(b+1 : ℕ)+(2*b+2 : ℕ)); omega)
  rw [l,r] at c
  exact absurd c (by decide)

/-- **Proposition 14.** The number `k(D)` is `Kernel.size π.ker D`. -/
theorem proposition14 {Δ Q : Type} [Group Δ] [Countable Δ] [Group Q] [Countable Q] (π : Δ →* Q)
    (sur : Function.Surjective π) (tract : Tractable π.ker) (b : ℕ)
    (hb : ∀ D ≤ π.ker, Group.FG D → Kernel.size π.ker D ≤ b) (k : ℕ) (h : Suffice Q k) :
    Suffice Δ (k+2*b) := by
  rw [two_mul]
  exact suffice_iff.mpr ((suffice_iff.mp h).lift sur ⟨(tractable_iff _).mp tract,hb⟩)

/-- **Corollary 15.** -/
theorem corollary15 (H : Type) [Group H] [Countable H] (m : ℕ) (M : ℕ → Subgroup H)
    [∀ i, (M i).Normal] (fin : Finite (H ⧸ M 0)) (bot : M m = ⊥) (down : ∀ i, M (i+1) ≤ M i)
    (e : ℕ → ℕ) (fac : ∀ i < m,
      (∃ d, (∀ a b : Factor (M (i+1)) (M i), a*b = b*a) ∧
        RationalRank (Factor (M (i+1)) (M i)) d ∧ e i = (d+1)*2^d) ∨
      (LocallyFiniteGroup (Factor (M (i+1)) (M i)) ∧
        SlowSeries ((M i).map (QuotientGroup.mk' (M (i+1)))) ∧ e i = 0)) :
    Suffice H (1+2*∑ i ∈ Finset.range m, e i) := by
  have := central_chain M bot down e fun i hi => by
    rcases fac i hi with ⟨d,ab,hd,h⟩|⟨a,b,h⟩
    · rw [h]
      exact bounded_factor ((comm_iff _ _).mp ab) ((rankLE_iff _ _ _).mpr fun _ he => hd.2 he)
    · rw [h]
      exact bounded_mild ((mild_iff _).mpr ⟨(locallyFinite_factor _ _).mp a,b⟩)
  rw [Finset.sum_congr rfl fun i _ => (two_mul (e i)).symm,← Finset.mul_sum] at this
  exact suffice_iff.mpr this

/-- **Lemma 16.** The chart serves all pairs of subgroups, and its only test is `1`. -/
theorem lemma16 {Q : Type} [Group Q] [Countable Q] (H : Subgroup Q) (k : ℕ) (h : Suffice H k)
    (P : Finset Q) (hP : ∀ g ∈ P, g ∈ H) : ∃ R : Finset Q,
      IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) Set.univ {1} :=
  (suffice_iff.mp h).chart P hP

end PolycyclicQuotients.Printed
