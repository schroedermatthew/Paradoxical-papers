import FiniteSeries.MixedTheorems

/-! # §6.2. Divergence of both growth ratios, including intermediate indices -/

noncomputable section
namespace FiniteSeries.Paint
open Set
open scoped Classical Pointwise

def Diverges (f : ℕ → ℕ) := ∀ p : ℕ, ∃ N : ℕ, ∀ m ≥ N, p*m < logStar (f m)

theorem interpolate {f : ℕ → ℕ} (a d : ℕ) (p : 0 < d)
    (b : ∀ n : ℕ, 0 < n → ∀ m : ℕ, a+d*n ≤ m → 4*n^2 < logStar (f m)) :
    Diverges f := by
  intro k
  let r := k*(a+d)+1
  refine ⟨a+d*r,?_⟩
  intro m h
  let n := (m-a)/d
  have l : r ≤ n := (Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm];omega)
  have low : a+d*n ≤ m := by
    have w : d*n ≤ m-a := Nat.mul_div_le _ _
    omega
  have u : m ≤ a+d+d*n := by
    have v := Nat.mod_lt (m-a) p
    have w : (m-a)%d+d*n = m-a := Nat.mod_add_div _ _
    omega
  have q : k*d ≤ n := by unfold r at l;rw [mul_add] at l;omega
  have z : k*(a+d) ≤ n := by unfold r at l;omega
  have pos : 0 < n := by unfold r at l;omega
  apply lt_of_le_of_lt _ (b n pos m low)
  apply (Nat.mul_le_mul_left k u).trans
  rw [mul_add k (a+d),← mul_assoc k d]
  exact (Nat.add_le_add z (Nat.mul_le_mul_right n q)).trans (by nlinarith)

variable {G P : Type} [Group G] [Group P] {π : G →* P} {t c e : G}

theorem fast_diverges (loc : LocallyFinite π) (hc : c ∈ π.ker) (he : e ∈ π.ker)
    (fast : Fast t c e) {A : Alphabet G} (h : Generates A) :
    Diverges (fun n => (↑(short A π.ker n) : Set G).ncard) ∧
    ∀ H : ℕ → Subgroup G, (∀ i, (↑(H i) : Set G).Finite) → Monotone H →
      (∀ g ∈ π.ker, ∃ a, g ∈ H a) → Stepwise A H →
      Diverges (fun n => (↑(H n) : Set G).ncard) := by
  obtain ⟨d₀,ht⟩ := h t
  let d := d₀+1
  have hd : 0 < d := Nat.succ_pos _
  have t1 : t ∈ A.T^d := A.words.mono (Nat.le_succ d₀) ht
  have t2 : t⁻¹ ∈ A.T^d := A.words.inv t1
  have power (x : G) (hx : x ∈ A.T^d) (n : ℕ) : x^n ∈ A.T^(d*n) := by
    rw [pow_mul];exact Finset.pow_mem_pow hx
  constructor
  · obtain ⟨a,w⟩ := length h {c,e}
    apply interpolate a (2*d) (by omega)
    intro n p m l
    have v : d*n+a+d*n ≤ m := by rw [mul_assoc] at l;omega
    have belong (x b : G) (x1 : x ∈ A.T^d) (b1 : b ∈ π.ker)
        (b2 : b ∈ ({c,e} : Finset G)) : Forward x b n ∈ short A π.ker m := by
      have i := power x x1 n
      exact Subgroup.subset_closure ⟨Subgroup.Normal.conj_mem _ b1 _,
        A.words.mono v (A.words.mul (A.words.mul i (w b2)) (A.words.inv i))⟩
    exact fast n p _ (short_finite loc A m)
      (belong t c t1 hc (by simp)) (belong _ e t2 he (by simp))
  intro H fin inc ex step
  obtain ⟨i,u⟩ := ex _ hc
  obtain ⟨j,v⟩ := ex _ he
  apply interpolate (max i j) d hd
  intro n p m l
  exact fast n p _ (fin m)
    (inc (show i+d*n ≤ m by omega) (advance step _ _ u (power _ t1 n)))
    (inc (show j+d*n ≤ m by omega) (advance step _ _ v (power _ t2 n)))

end FiniteSeries.Paint

namespace FiniteSeries.Model
open Paint
open scoped Classical Pointwise

/-- The displayed estimates following the site calculation apply to either extension. -/
theorem divergence {Q P : Type} [Group Q] [Group P]
    (χ : Q →* Multiplicative ℤ) (q : Q) (u : (χ q).toAdd = 1)
    (π : group χ →* P) (loc : LocallyFinite π) (candidate : Rows.Candidate P)
    (S : Alphabet (group χ)) (g : Generates S) :
    Diverges (fun n => (↑(short S π.ker n) : Set (group χ)).ncard) ∧
    ∀ H : ℕ → Subgroup (group χ), (∀ i, (↑(H i) : Set (group χ)).Finite) → Monotone H →
      (∀ x ∈ π.ker, ∃ a, x ∈ H a) → Stepwise S H →
      Diverges (fun n => (↑(H n) : Set (group χ)).ncard) := by
  obtain ⟨_,c,_,e,f⟩ := Rows.witnesses (sites χ q u) (fun Y fin sub =>
    locally_finite χ Y fin (fun _ h => le_kernel χ (sub h))) π candidate
  exact fast_diverges loc c e f g

#print axioms divergence

end FiniteSeries.Model
