import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.NatInt
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Adjoining one normal root

For a nonzero element a, use pairs (x,n) to represent x plus n copies
of the root. We identify pairs of equal residue modulo k by comparing
their values after rounding the number of copies up to a multiple of k.
This also imposes the required equalities after adding a single root.
-/

namespace Paper2

variable {M : Type} [AddCommMonoid M]

namespace RootExtension

private def rounds (k n : ℕ) := (k - 1 + n) / k

private theorem zero_rounds {k : ℕ} (hk : 0 < k) : rounds k 0 = 0 :=
  Nat.div_eq_of_lt (by omega : k - 1 + 0 < k)

private theorem one_round {k : ℕ} (hk : 0 < k) : rounds k 1 = 1 := by
  rw [rounds, Nat.sub_add_cancel hk, Nat.div_self hk]

private theorem full_round {k : ℕ} (hk : 0 < k) : rounds k k = 1 := by
  rw [rounds, Nat.add_div_right _ hk, Nat.div_eq_of_lt (by omega : k - 1 < k)]

/-- When the residue is fixed, adding r copies of the root increases
the rounded count by the same amount in both representatives. -/
private theorem same_increment {k n m : ℕ} (hk : 0 < k) (h : n % k = m % k) (r : ℕ) :
    ∃ s, rounds k (n + r) = rounds k n + s ∧ rounds k (m + r) = rounds k m + s := by
  have hm : (k - 1 + n) % k = (k - 1 + m) % k := by
    rw [Nat.add_mod, Nat.add_mod (k - 1) m, h]
  refine ⟨r / k + if k ≤ (k - 1 + m) % k + r % k then 1 else 0, ?_, ?_⟩
  · unfold rounds
    rw [← Nat.add_assoc, Nat.add_div hk, hm, Nat.add_assoc]
  · unfold rounds
    rw [← Nat.add_assoc, Nat.add_div hk, Nat.add_assoc]

private def normal (a : M) (k : ℕ) (p : M × ℕ) : ℕ × M :=
  (p.2 % k, p.1 + rounds k p.2 • a)

private theorem translate {a : M} {k : ℕ} (hk : 0 < k) {p q : M × ℕ}
    (h : normal a k p = normal a k q) (z : M × ℕ) :
    normal a k (p + z) = normal a k (q + z) := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨s, hp, hq⟩ := same_increment hk h₁ z.2
  apply Prod.ext
  · change (p.2 + z.2) % k = (q.2 + z.2) % k
    rw [Nat.add_mod, Nat.add_mod q.2 z.2, h₁]
  · change p.1 + z.1 + rounds k (p.2 + z.2) • a =
      q.1 + z.1 + rounds k (q.2 + z.2) • a
    rw [hp, hq, add_smul, add_smul, add_add_add_comm, h₂, add_add_add_comm]

private def relation (a : M) (k : ℕ) (hk : 0 < k) : AddCon (M × ℕ) where
  toSetoid := Setoid.ker (normal a k)
  add' := by
    intro w x y z h₁ h₂
    refine (translate hk (a := a) (p := w) (q := x) h₁ y).trans ?_
    rw [add_comm x y, add_comm x z]
    exact translate hk h₂ x

private theorem vanishes (hc : ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0)
    {a : M} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k)
    (p : M × ℕ) (h : (relation a k hk).mk' p = 0) : p = 0 := by
  have hn : normal a k p = normal a k 0 := (relation a k hk).eq.mp h
  have hv : p.1 + rounds k p.2 • a = 0 := by
    simpa [normal, zero_rounds hk] using congrArg Prod.snd hn
  obtain ⟨hp, hz⟩ := hc _ _ hv
  refine Prod.ext hp ?_
  change p.2 = 0
  by_contra! hpos
  have hr : 0 < rounds k p.2 := Nat.div_pos (by omega : k ≤ k - 1 + p.2) hk
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [he, succ_nsmul] at hz
  exact ha (hc _ _ hz).2

end RootExtension

open RootExtension

/-- The single-root extension used in the normal divisibility step.
The original monoid embeds, and every equality after adding a also holds
after adding its new kth root. -/
theorem extend_root [Countable M] (hc : ∀ a b : M, a+b=0 → a=0 ∧ b=0)
    (a : M) (k : ℕ) (hk : 0 < k) :
    ∃ (N : Type) (_ : AddCommMonoid N) (_ : Countable N),
      (∀ x y : N, x+y=0 → x=0 ∧ y=0) ∧
      ∃ f : M →+ N, Function.Injective f ∧
        ∃ u : N, k • u = f a ∧ ∀ x y : M, x+a = y+a → f x + u = f y + u := by
  by_cases ha : a = 0
  · subst a
    exact ⟨M, inferInstance, inferInstance, hc, AddMonoidHom.id M, Function.injective_id,
      0, by simp, fun _ _ h => h⟩
  let c := relation a k hk
  let f := c.mk'.comp (AddMonoidHom.inl M ℕ)
  let : Countable c.Quotient := (AddCon.mk'_surjective (c := c)).countable
  refine ⟨c.Quotient, inferInstance, inferInstance, ?_, f, ?_, c.mk' (0, 1), ?_, ?_⟩
  · intro x y
    obtain ⟨p, rfl⟩ := (AddCon.mk'_surjective (c := c)) x
    obtain ⟨q, rfl⟩ := (AddCon.mk'_surjective (c := c)) y
    rw [← map_add]
    intro eq
    have hpq := vanishes hc ha hk (p + q) eq
    have h₁ : p.1 + q.1 = 0 := congrArg Prod.fst hpq
    have h₂ : p.2 + q.2 = 0 := congrArg Prod.snd hpq
    obtain ⟨hp, hq⟩ := hc _ _ h₁
    obtain ⟨hn, hm⟩ := Nat.add_eq_zero_iff.mp h₂
    rw [show p = 0 from Prod.ext hp hn, show q = 0 from Prod.ext hq hm, map_zero]
    exact ⟨rfl, rfl⟩
  · intro x y he
    have eq : normal a k (x, 0) = normal a k (y, 0) := c.eq.mp he
    simpa [normal, zero_rounds hk] using congrArg Prod.snd eq
  · rw [← map_nsmul]
    apply c.eq.mpr
    change normal a k (k • (0, 1)) = normal a k (a, 0)
    simp [normal, Prod.smul_mk, full_round hk, zero_rounds hk]
  · intro x y he
    change c.mk' (x, 0) + c.mk' (0, 1) = c.mk' (y, 0) + c.mk' (0, 1)
    rw [← map_add, ← map_add]
    apply c.eq.mpr
    change normal a k ((x, 0) + (0, 1)) = normal a k ((y, 0) + (0, 1))
    simp [normal, one_round hk, he]

end Paper2

