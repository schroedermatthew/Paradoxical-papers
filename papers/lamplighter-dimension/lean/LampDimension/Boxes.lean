import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # §6.3. Qualitative clock input from the project's earlier Corollary 2

This argument supplies clocks at arbitrary accuracy. It gives no claim about
the quantitative list size or simultaneous diameter in Theorem A. -/

set_option autoImplicit false

namespace MajorityClock

open Finset Filter

/-! A finite set of commuting increments admits simultaneous small expansion.
The bound on the images of the exponent boxes allows all relations among generators. -/

private lemma exponentBoxes {G : Type} [Group G] (P : G → Prop) (one : P 1)
    (prod : ∀ x y, P x → P y → P (x * y))
    (comm : ∀ x y, P x → P y → x * y = y * x)
    (S : Finset G) (hS : ∀ s ∈ S, P s) :
    ∃ B : ℕ → Finset G, ∀ n, 1 ∈ B n ∧ (∀ x ∈ B n, P x) ∧
      (B n).card ≤ (n+1)^S.card ∧ B n ⊆ B (n+1) ∧
      ∀ x ∈ B n, ∀ s ∈ S, x * s ∈ B (n+1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => {1}, ?_⟩
    simp [one]
  | @insert a S ha ih =>
    have pa := hS a (mem_insert_self ..)
    obtain ⟨B, hB⟩ := ih (fun s hs => hS s (mem_insert_of_mem hs))
    have powers (k : ℕ) : P (a^k) := by
      induction k with
      | zero => simpa using one
      | succ k h => rw [pow_succ]; exact prod _ _ h pa
    let f (p : G × ℕ) := p.1 * a ^ p.2
    refine ⟨fun n => ((B n) ×ˢ range (n+1)).image f, fun n => ?_⟩
    obtain ⟨unit, good, bound, mono, step⟩ := hB n
    refine ⟨mem_image.mpr ⟨(1, 0), mem_product.mpr ⟨unit, by simp⟩, by simp [f]⟩,
      ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨y,k⟩, h, rfl⟩ := mem_image.mp hx
      exact prod _ _ (good y (mem_product.mp h).1) (powers k)
    · refine card_image_le.trans ?_
      rw [card_product, card_range, card_insert_of_notMem ha, pow_succ]
      exact Nat.mul_le_mul_right _ bound
    · intro x hx
      obtain ⟨⟨y,k⟩, h, rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hk⟩ := mem_product.mp h
      exact mem_image.mpr ⟨(y,k), mem_product.mpr
        ⟨mono hy, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk))⟩, rfl⟩
    · intro x hx s hs
      obtain ⟨⟨y,k⟩, h, rfl⟩ := mem_image.mp hx
      obtain ⟨hy,hk⟩ := mem_product.mp h
      rcases mem_insert.mp hs with rfl | hs
      · refine mem_image.mpr ⟨(y,k+1), mem_product.mpr
          ⟨mono hy, mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk))⟩, ?_⟩
        simp [f, pow_succ, mul_assoc]
      · refine mem_image.mpr ⟨(y*s,k), mem_product.mpr
          ⟨step y hy s hs, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk))⟩, ?_⟩
        change y * s * a^k = y * a^k * s
        rw [mul_assoc, comm s _ (hS s (mem_insert_of_mem hs)) (powers k), mul_assoc]

private lemma smallStep (b : ℕ → ℝ) (k : ℕ) (unit : 1 ≤ b 0)
    (nonneg : ∀ n, 0 ≤ b n)
    (bound : ∀ n, b n ≤ ((n : ℝ) + 1)^k) (δ : ℝ) (hd : 0 < δ) :
    ∃ n, (1 - δ) * b (n+1) ≤ b n := by
  by_contra! large
  let r := 1 + δ
  have hr : 1 < r := by dsimp [r]; linarith
  have pos : 0 < r := by linarith
  have grows (n : ℕ) : r ^ n ≤ b n := by
    induction n with
    | zero => simpa using unit
    | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right ih pos.le).trans ?_
      dsimp [r]
      have hincr := mul_lt_mul_of_pos_right (large n) pos
      dsimp [r] at hincr
      nlinarith [mul_nonneg (sq_nonneg δ) (nonneg (n+1))]
  have tends := tendsto_pow_const_div_const_pow_of_one_lt k hr
  obtain ⟨m, hp, hm⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tends.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / r by positivity)))).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  change (↑(n+1 : ℕ) : ℝ)^k / r^(n+1) < 1 / r at hm
  rw [Nat.cast_add, Nat.cast_one, div_lt_div_iff₀ (pow_pos pos _) pos, one_mul, pow_succ] at hm
  exact (not_lt.mpr ((grows n).trans (bound n))) ((mul_lt_mul_iff_left₀ pos).mp hm)

private lemma commutingStep {G : Type} [Group G] (P : G → Prop) (one : P 1)
    (prod : ∀ x y, P x → P y → P (x * y))
    (comm : ∀ x y, P x → P y → x * y = y * x)
    (S : Finset G) (hS : ∀ s ∈ S, P s) (δ : ℝ) (hd : 0 < δ) :
    ∃ B C : Finset G, 1 ∈ B ∧ (∀ x ∈ B, P x) ∧ (∀ x ∈ C, P x) ∧
      (1 - δ) * (C.card : ℝ) ≤ (B.card : ℝ) ∧
      ∀ x ∈ B, ∀ s ∈ S, x * s ∈ C := by
  obtain ⟨B, hB⟩ := exponentBoxes P one prod comm S hS
  have unit : 1 ≤ (B 0).card := card_pos.mpr ⟨1, (hB 0).1⟩
  obtain ⟨n, good⟩ := smallStep (fun n => ((B n).card : ℝ)) S.card
    (by exact_mod_cast unit) (fun _ => by positivity)
    (fun n => by exact_mod_cast (hB n).2.2.1) δ hd
  exact ⟨B n, B (n+1), (hB n).1, (hB n).2.1, (hB (n+1)).2.1, good, (hB n).2.2.2.2⟩

/-- Small right expansion by a finite set in an abelian-by-cyclic group. -/
private lemma rightExpansion {G : Type} [Group G] (χ : G → ℤ)
    (mul : ∀ a b, χ (a*b) = χ a + χ b) (t : G) (ht : χ t = 1)
    (comm : ∀ a b, χ a = 0 → χ b = 0 → a*b = b*a)
    (R : Finset G) (ε : ℝ) (he : 0 < ε) :
    ∃ L U : Finset G, L.Nonempty ∧ (1-ε) * (U.card : ℝ) ≤ (L.card : ℝ) ∧
      ∀ a ∈ L, ∀ r ∈ R, a * r ∈ U := by
  classical
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have h1 : 0 ≤ 1 - δ := by
    have : δ ≤ 1/2 := min_le_right _ _
    linarith
  have h2 : 1 - ε ≤ (1 - δ) * (1 - δ) := by
    have : δ ≤ ε/2 := min_le_left _ _
    nlinarith [sq_nonneg δ]
  have zero : χ 1 = 0 := by
    have := mul 1 1
    rw [one_mul] at this
    omega
  have neg (a : G) : χ a⁻¹ = -χ a := by
    have := mul a a⁻¹
    rw [mul_inv_cancel, zero] at this
    omega
  have height (z : ℤ) : χ (t^z) = z := by
    let f := MonoidHom.mk' (fun a => Multiplicative.ofAdd (χ a))
      (fun a b => congrArg Multiplicative.ofAdd (mul a b))
    change (f (t^z)).toAdd = z
    rw [map_zpow, Int.toAdd_zpow]
    change χ t * z = z
    rw [ht, one_mul]
  -- Choose the height set first. Its elements are determined by their heights.
  let V (a : G) := a = t^(χ a)
  have vprod : ∀ a b, V a → V b → V (a*b) := by
    intro a b ha hb
    unfold V
    rw [mul, zpow_add]
    exact congrArg₂ (· * ·) ha hb
  have vcomm : ∀ a b, V a → V b → a*b = b*a := by
    intro a b ha hb
    exact (vprod a b ha hb).trans <| by
      rw [mul, add_comm, ← mul]
      exact (vprod b a hb ha).symm
  let lift (r : G) := t^(χ r)
  have vs : ∀ s ∈ R.image lift, V s := by
    intro s hs
    obtain ⟨r, _, rfl⟩ := mem_image.mp hs
    unfold V lift
    rw [height]
  obtain ⟨I,J,i1,iv,jv,ih,istep⟩ := commutingStep V (by simp [V, zero])
    vprod vcomm _ vs δ hd
  -- Right multiplication changes the kernel coordinate by a finite list
  -- of corrections depending on the original height and the increment.
  let changeAt (p : G × G) := p.1 * p.2 * (p.1 * lift p.2)⁻¹
  have hs : ∀ s ∈ (I ×ˢ R).image changeAt, χ s = 0 := by
    intro s hs
    obtain ⟨⟨i,r⟩, _, rfl⟩ := mem_image.mp hs
    change χ (i * r * (i * t^(χ r))⁻¹) = 0
    rw [mul, neg, mul, mul, height, add_neg_cancel]
  obtain ⟨B,C,b1,bk,ck,bh,bstep⟩ := commutingStep (fun a => χ a = 0) zero
    (fun a b ha hb => by rw [mul, ha, hb, add_zero]) comm _ hs δ hd
  let join (p : G × G) := p.1 * p.2
  have count (A D : Finset G) (ak : ∀ a ∈ A, χ a = 0) (dv : ∀ i ∈ D, V i) :
      ((A ×ˢ D).image join).card = A.card * D.card := by
    rw [← card_product]
    apply card_image_of_injOn
    rintro ⟨a,i⟩ h ⟨b,j⟩ h' eq
    obtain ⟨ha,hi⟩ := mem_product.mp h
    obtain ⟨hb,hj⟩ := mem_product.mp h'
    change a * i = b * j at eq
    have eqh := congrArg χ eq
    rw [mul, mul, ak a ha, ak b hb, zero_add, zero_add] at eqh
    have ij : i = j := (dv i hi).trans ((congrArg (fun z : ℤ => t^z) eqh).trans (dv j hj).symm)
    subst j
    exact Prod.ext (mul_right_cancel eq) rfl
  refine ⟨(B ×ˢ I).image join, (C ×ˢ J).image join,
    ⟨join (1,1), mem_image.mpr ⟨(1,1), mem_product.mpr ⟨b1,i1⟩, rfl⟩⟩,
    ?_, ?_⟩
  · rw [count B I bk iv, count C J ck jv, Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ ((1-δ) * (1-δ)) * ((C.card : ℝ) * J.card) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((1-δ) * C.card) * ((1-δ) * J.card) := by ring
      _ ≤ _ := mul_le_mul bh ih (by positivity) (by positivity)
  · intro a ha r hr
    obtain ⟨⟨b,i⟩, h, rfl⟩ := mem_image.mp ha
    obtain ⟨hb,hi⟩ := mem_product.mp h
    refine mem_image.mpr ⟨(b * changeAt (i,r), i * lift r), mem_product.mpr
      ⟨bstep b hb _ (mem_image.mpr ⟨(i,r), mem_product.mpr ⟨hi,hr⟩, rfl⟩),
        istep i hi _ (mem_image_of_mem lift hr)⟩, ?_⟩
    change b * (i * r * (i * lift r)⁻¹) * (i * lift r) = b * i * r
    rw [mul_assoc, inv_mul_cancel_right, mul_assoc]

/-- A right Følner common core for all translates by the given finite set. -/
theorem boxes {G : Type} [Group G] (χ : G → ℤ)
    (mul : ∀ a b, χ (a*b) = χ a + χ b) (t : G) (ht : χ t = 1)
    (comm : ∀ a b, χ a = 0 → χ b = 0 → a*b = b*a)
    (T : Finset G) (ε : ℝ) (he : 0 < ε) :
    ∃ L Q U : Finset G, L.Nonempty ∧ (1-ε) * (U.card : ℝ) ≤ (L.card : ℝ) ∧
      ∀ g ∈ T, (∀ a ∈ L, a * g⁻¹ ∈ Q) ∧ (∀ a ∈ Q, a * g ∈ U) := by
  classical
  let pair (p : G × G) := p.1⁻¹ * p.2
  obtain ⟨L,U,ne,large,step⟩ := rightExpansion χ mul t ht comm
    ((T ×ˢ T).image pair) ε he
  let back (p : G × G) := p.1 * p.2⁻¹
  refine ⟨L, (L ×ˢ T).image back, U, ne, large, fun g hg => ⟨?_, ?_⟩⟩
  · intro a ha
    exact mem_image.mpr ⟨(a,g), mem_product.mpr ⟨ha,hg⟩, rfl⟩
  · intro a ha
    obtain ⟨⟨b,h⟩, hbh, rfl⟩ := mem_image.mp ha
    obtain ⟨hb,hh⟩ := mem_product.mp hbh
    change b * h⁻¹ * g ∈ U
    rw [mul_assoc]
    exact step b hb _ (mem_image.mpr ⟨(h,g), mem_product.mpr ⟨hh,hg⟩, rfl⟩)

end MajorityClock
