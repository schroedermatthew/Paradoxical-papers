import SubexponentialRanks.Growth

/-! # §6.3. Counting every finite path, including ones with no continuation -/

open Set
open scoped Classical
noncomputable section
namespace SubexponentialRanks

private theorem ncard_biUnion {X Y : Type} {S : Set X} (s : S.Finite) (A : X → Set Y)
    (m : ℕ) (h : ∀ y ∈ S, (A y).ncard ≤ m) : (⋃ y ∈ S, A y).ncard ≤ S.ncard*m := by
  induction S, s using Set.Finite.induction_on with
  | empty => simp
  | @insert x S hn hs ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem hn hs,add_mul,one_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h _ (mem_insert _ _))
      (ih fun y hy => h y (mem_insert_of_mem _ hy)))


variable {X : Type} {R : X → X → Prop} {K : ℕ}

/-- The delay counts remaining forced moves before the next possible branch. -/
structure Delays (R : X → X → Prop) (K : ℕ) where
  delay : X → ℕ
  finite : ∀ x, {y | R x y}.Finite
  binary : ∀ x, {y | R x y}.ncard ≤ 2
  forced : ∀ x, 0 < delay x → {y | R x y}.ncard ≤ 1
  step : ∀ x y, R x y → delay x ≤ delay y + 1
  restart : ∀ x y, R x y → delay x = 0 → K ≤ delay y + 1

/-- Lists include both endpoints of the path. -/
def walks (R : X → X → Prop) : ℕ → X → Set (List X)
  | 0, x => {[x]}
  | n+1, x => List.cons x '' (⋃ y ∈ {y | R x y}, walks R n y)

theorem Delays.walks_finite (D : Delays R K) (n : ℕ) (x : X) : (walks R n x).Finite := by
  induction n generalizing x with
  | zero => exact finite_singleton _
  | succ n ih => exact ((D.finite x).biUnion fun y _ => ih y).image _

theorem Delays.budget (D : Delays R K) (n : ℕ) (x : X) (m : ℕ)
    (h : n ≤ D.delay x + m*K) : (walks R n x).ncard ≤ 2^m := by
  induction n generalizing x m with
  | zero => simp only [walks,Set.ncard_singleton]; exact Nat.one_le_pow _ _ (by decide)
  | succ n ih =>
    have budget : ∃ j : ℕ, {y | R x y}.ncard * 2^j ≤ 2^m ∧
        ∀ y, R x y → n ≤ D.delay y + j*K := by
      by_cases b : D.delay x = 0
      · cases m with
        | zero => simp [b] at h
        | succ m =>
          refine ⟨m,?_,fun y e => ?_⟩
          · rw [pow_succ']
            exact Nat.mul_le_mul_right _ (D.binary x)
          · rw [Nat.succ_mul] at h
            have := D.restart x y e b
            omega
      · refine ⟨m,?_,fun y e => ?_⟩
        · simpa only [one_mul] using Nat.mul_le_mul_right (2^m) (D.forced x (by omega))
        · have := D.step x y e
          omega
    obtain ⟨j,a,c⟩ := budget
    rw [walks]
    refine (Set.ncard_image_le ((D.finite x).biUnion fun y _ => D.walks_finite n y)).trans ?_
    exact (ncard_biUnion (D.finite x) (walks R n) (2^j)
      fun y e => ih y j (c y e)).trans a

/-- Equation (3), with the ceiling expressed by integer division. -/
theorem equation3 (D : Delays R K) (pos : 0 < K) (n : ℕ) (x : X) :
    (walks R n x).ncard ≤ 2^((n+K-1)/K) := by
  apply D.budget
  have e := Nat.div_add_mod (n+K-1) K
  rw [mul_comm] at e
  have := Nat.mod_lt (n+K-1) pos
  omega

#print axioms equation3
end SubexponentialRanks
