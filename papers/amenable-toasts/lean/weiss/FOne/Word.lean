import FOne.Base

/-! # Word-metric covers from finite move covers

We use the closed balls of the extended word metric on a left action. Within
each measurable member of a cover we take components using steps of length
at most `r`, as in the walk formulation of GMRS, Definition 2.2.
-/

set_option autoImplicit false
open scoped Classical Pointwise
open Filter

namespace FOne

variable {G X : Type*} [Group G] [MulAction G X] {S : Finset G} {r t : ℕ}

/-- Word distance at most `r` on the action. Since `1 ∈ S` for symmetric moves,
shorter words can be padded to length `r`. Points in distinct orbits are
never at finite distance. -/
def WordLE (S : Finset G) (r : ℕ) (x y : X) : Prop :=
  Adj (S ^ r) x y

theorem SymmMoves.pow (hs : SymmMoves S) (r : ℕ) : SymmMoves (S ^ r) := by
  have hinv : S⁻¹ = S := by
    ext g
    rw [Finset.mem_inv']
    exact ⟨fun hg => by simpa using hs.2 _ hg, hs.2 g⟩
  refine ⟨Finset.one_mem_pow hs.1, fun g hg => ?_⟩
  simpa only [← inv_pow, hinv] using Finset.inv_mem_inv hg

variable {x y z : X}

theorem wordLE_zero_iff : WordLE S 0 x y ↔ x = y := by
  simp [WordLE, Adj, Finset.mem_one]

theorem WordLE.refl (hs : SymmMoves S) (r : ℕ) (x : X) : WordLE S r x x :=
  ⟨1, Finset.one_mem_pow hs.1, one_smul G x⟩

theorem WordLE.mono (h : WordLE S r x y) (hs : SymmMoves S) (hrt : r ≤ t) :
    WordLE S t x y := by
  obtain ⟨g, hg, hxy⟩ := h
  exact ⟨g, Finset.pow_subset_pow_right hs.1 hrt hg, hxy⟩

theorem WordLE.symm (h : WordLE S r x y) (hs : SymmMoves S) : WordLE S r y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (hs.pow r).2 g hg, inv_smul_smul g x⟩

theorem WordLE.trans (hxy : WordLE S r x y) (hyz : WordLE S t y z) :
    WordLE S (r + t) x z := by
  obtain ⟨g, hg, rfl⟩ := hxy
  obtain ⟨h, hh, rfl⟩ := hyz
  refine ⟨h * g, ?_, mul_smul h g x⟩
  rw [Nat.add_comm, pow_add]
  exact Finset.mul_mem_mul hh hg

theorem finite_wordBall (S : Finset G) (r : ℕ) (x : X) :
    {y | WordLE S r x y}.Finite :=
  (S ^ r).finite_toSet.image (fun g => g • x)

theorem exists_wordLE_iff (hgen : ∀ g : G, ∃ n : ℕ, g ∈ S ^ n) :
    (∃ r : ℕ, WordLE S r x y) ↔ ∃ g : G, g • x = y := by
  constructor
  · rintro ⟨_, g, _, h⟩
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    obtain ⟨n, hn⟩ := hgen g
    exact ⟨n, g, hn, h⟩

/-- The vertices of the entire walk, including its endpoints, belong to `U`. -/
def WordComponent (S : Finset G) (r : ℕ) (U : Set X) (x y : U) : Prop :=
  Relation.ReflTransGen (fun u v : U => WordLE S r u.val v.val) x y

/-- A cover by `k` measurable sets with one diameter bound for all their
`r`-components. The bound can depend on the scale and the cover. -/
def WordCover (S : Finset G) (X : Type*) [MeasurableSpace X] [MulAction G X]
    (r k : ℕ) : Prop :=
  ∃ (U : Fin k → Set X) (D : ℕ),
    (∀ i, MeasurableSet (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    ∀ (i : Fin k) (x y : U i), WordComponent S r (U i) x y → WordLE S D x.val y.val

/-- Subexponential Borel dimension growth, bounding the number of sets
itself at every sufficiently large integer scale. -/
def Subexp (S : Finset G) (X : Type*) [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ b : ℝ, 1 < b → ∀ᶠ r : ℕ in atTop,
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ b ^ r ∧ WordCover S X r k

variable [MeasurableSpace X]

/-- The finite set of center displacements fits in some word ball. Agreement
along a walk then puts both endpoints within that radius of the same center. -/
theorem HasCover.wordCover {k : ℕ} (h : HasCover (S ^ r) X k) (hs : SymmMoves S)
    (hgen : ∀ g : G, ∃ n : ℕ, g ∈ S ^ n) : WordCover S X r k := by
  obtain ⟨F, A, c, hmeas, hdisp, hedge, hcov⟩ := h
  choose len hlen using hgen
  let R := F.sup len
  have hcenter (x : X) (i : Fin k) (hx : A x i) : WordLE S R x (c x i) := by
    obtain ⟨g, hg, hgx⟩ := hdisp x i hx
    exact ⟨g, Finset.pow_subset_pow_right hs.1 (Finset.le_sup hg) (hlen g), hgx⟩
  refine ⟨fun i => {x | A x i}, R + R, hmeas, hcov, ?_⟩
  intro i x y hwalk
  have heq : c x.val i = c y.val i := by
    unfold WordComponent at hwalk
    induction hwalk with
    | refl => rfl
    | @tail u v _ huv ih => exact ih.trans (hedge _ _ huv i u.property v.property)
  have hx := hcenter x.val i x.property
  rw [heq] at hx
  exact hx.trans ((hcenter y.val i y.property).symm hs)

/-- At every positive scale the number of sets is polynomial in the scale
of degree at most `p`. No growth bound on the component diameters is needed. -/
theorem polynomial_word_of_cover (C p : ℕ)
    (h : ∀ (T : Finset G) (d : ℕ), SymmMoves T → 1 ≤ d → T.card ≤ 2 ^ d →
      HasCover T X (C * d ^ p))
    (S : Finset G) (hs : SymmMoves S) (hgen : ∀ g : G, ∃ r : ℕ, g ∈ S ^ r)
    (r : ℕ) (hr : 1 ≤ r) :
    WordCover S X r (C * (Nat.log 2 S.card + 1) ^ p * r ^ p) := by
  let L := Nat.log 2 S.card + 1
  have hd : 1 ≤ L * r := Nat.mul_pos (Nat.succ_pos _) hr
  have hcard : (S ^ r).card ≤ 2 ^ (L * r) := by
    rw [pow_mul]
    have hL : S.card ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card).le
    exact Finset.card_pow_le.trans (Nat.pow_le_pow_left hL r)
  have hcover := (h (S ^ r) (L * r) (hs.pow r) hd hcard).wordCover hs hgen
  simpa only [mul_pow, ← mul_assoc, L] using hcover

/-- The word-metric conclusion of Conjecture F(1) from a uniform cover
bound for finite symmetric move sets. -/
theorem word_of_cover {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    (C p : ℕ) (hc : 0 < C) (hp : 0 < p)
    (h : ∀ (T : Finset G) (d : ℕ), SymmMoves T → 1 ≤ d → T.card ≤ 2 ^ d →
      HasCover T X (C * d ^ p))
    (S : Finset G) (hs : SymmMoves S) (hgen : ∀ g : G, ∃ r : ℕ, g ∈ S ^ r) :
    Subexp S X := by
  intro b hb
  let K := C * (Nat.log 2 S.card + 1) ^ p
  have hK : 0 < K := Nat.mul_pos hc (Nat.pow_pos (Nat.succ_pos _))
  have hlim := ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p hb).const_mul_left
    (K : ℝ)).eventuallyLE
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim] with r hr hbound
  refine ⟨K * r ^ p, Nat.mul_pos hK (hr.trans (Nat.le_self_pow hp.ne' r)), ?_,
    polynomial_word_of_cover C p h S hs hgen r hr⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  simpa only [Nat.cast_mul, Nat.cast_pow] using hbound

end FOne
