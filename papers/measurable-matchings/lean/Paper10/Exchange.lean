import Paper10.Components
import Paper10.Factor
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Paper 10: the finite matching exchange argument (proof of Proposition 14)

If a matching `n` of a finite graph leaves fewer vertices uncovered than a matching `m`, then another matching covers all vertices that `m`
covers, and more (`exchange`). We consider orbits of the permutation `ρ = m n` containing a vertex fixed by `m`. An orbit of odd
length that contains a fixed point of `m` contains a fixed point of `n` as well. So there is an orbit of even length with a fixed point of `m`,
and on this orbit we can replace `m` by `n`.
-/

namespace Paper10

open Set Function

variable {V : Type*} [Finite V] {H : SimpleGraph V} {m n : V → V}

theorem exchange (hm : IsMatching H m) (hn : IsMatching H n) (h : {v | n v = v}.ncard < {v | m v = v}.ncard) :
    ∃ m', IsMatching H m' ∧ (∀ v, m v ≠ v → m' v ≠ v) ∧ ∃ v, m v = v ∧ m' v ≠ v := by
  classical
  let M : Equiv.Perm V := ⟨m, m, hm.invol, hm.invol⟩
  let N : Equiv.Perm V := ⟨n, n, hn.invol, hn.invol⟩
  have hM : M * M = 1 := Equiv.ext hm.invol
  have hN : N * N = 1 := Equiv.ext hn.invol
  let ρ : Equiv.Perm V := M * N
  have hρ : ρ⁻¹ = N * M := inv_eq_of_mul_eq_one_right (by
    change M * N * (N * M) = 1
    rw [mul_assoc, ← mul_assoc N N M, hN, one_mul, hM])
  -- both matchings reverse the orbits
  have hNρ : ∀ k : ℤ, N * ρ ^ k = ρ ^ (-k) * N := fun k => by
    have h1 : SemiconjBy N ρ ρ⁻¹ := by
      change N * (M * N) = ρ⁻¹ * N
      rw [hρ, mul_assoc]
    have h2 := h1.zpow_right k
    rw [inv_zpow'] at h2; exact h2
  have hMρ : ∀ k : ℤ, M * ρ ^ k = ρ ^ (-k) * M := fun k => by
    have h1 : SemiconjBy M ρ ρ⁻¹ := by
      change M * (M * N) = ρ⁻¹ * M
      rw [hρ, ← mul_assoc, hM, one_mul, mul_assoc, hM, mul_one]
    have h2 := h1.zpow_right k
    rw [inv_zpow'] at h2; exact h2
  have key : ∀ x, m x = x → ∀ k : ℤ, n ((ρ ^ k) x) = (ρ ^ (-k - 1)) x ∧ m ((ρ ^ k) x) = (ρ ^ (-k)) x := by
    intro x hx k
    have hNx : N x = ρ⁻¹ x := by rw [hρ, Equiv.Perm.mul_apply]; exact congrArg n hx.symm
    constructor
    · have h1 := congrArg (fun σ : Equiv.Perm V => σ x) (hNρ k)
      simp only [Equiv.Perm.mul_apply] at h1
      rw [hNx, ← zpow_neg_one, ← Equiv.Perm.mul_apply (ρ ^ (-k)) (ρ ^ (-1 : ℤ)), ← zpow_add] at h1
      exact h1
    · have h1 := congrArg (fun σ : Equiv.Perm V => σ x) (hMρ k)
      simp only [Equiv.Perm.mul_apply] at h1
      rw [show M x = x from hx] at h1
      exact h1
  have hper : ∀ x, x ∈ periodicPts ρ := fun x => by
    have h1 := (ρ.injective).mem_periodicPts x
    exact h1
  -- an orbit of even length
  obtain ⟨x, hx, heven⟩ : ∃ x, m x = x ∧ Even (minimalPeriod ρ x) := by
    by_contra! hodd
    refine absurd h (not_lt.2 ?_)
    let F : V → V := fun x => ρ^[(minimalPeriod ρ x - 1) / 2] x
    refine ncard_le_ncard_of_injOn F (fun x hx => ?_) (fun x hx y hy hxy => ?_) (toFinite _)
    · obtain ⟨k, hk⟩ := hodd x hx
      have h1 : F x = (ρ ^ (k : ℤ)) x := by
        change ρ^[(minimalPeriod ρ x - 1) / 2] x = _
        rw [show (minimalPeriod ρ x - 1) / 2 = k by omega, zpow_natCast, Equiv.Perm.iterate_eq_pow]
      rw [mem_ofPred_eq, h1, (key x hx k).1]
      have h2 : (ρ ^ (2 * k + 1 : ℤ)) x = x := by
        have h3 := isPeriodicPt_minimalPeriod ρ x
        rw [hk, IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← zpow_natCast] at h3
        exact_mod_cast h3
      calc (ρ ^ (-(k : ℤ) - 1)) x = (ρ ^ (-(k : ℤ) - 1)) ((ρ ^ (2 * k + 1 : ℤ)) x) := by rw [h2]
        _ = (ρ ^ (k : ℤ)) x := by rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
    · have h1 : minimalPeriod ρ x = minimalPeriod ρ y := by
        rw [← minimalPeriod_apply_iterate (hper x) ((minimalPeriod ρ x - 1) / 2), ← minimalPeriod_apply_iterate (hper y) ((minimalPeriod ρ y - 1) / 2)]
        exact congrArg (minimalPeriod ρ) hxy
      change ρ^[(minimalPeriod ρ x - 1) / 2] x = ρ^[(minimalPeriod ρ y - 1) / 2] y at hxy
      rw [h1] at hxy
      exact ρ.injective.iterate _ hxy
  -- the orbit has no fixed points of `n`
  let O : Set V := {v | ∃ k : ℤ, (ρ ^ k) x = v}
  have hO1 : ∀ v ∈ O, n v ≠ v := by
    rintro _ ⟨k, rfl⟩ h1
    rw [(key x hx k).1] at h1
    have h2 : (ρ ^ (2 * k + 1)) x = x := by
      calc (ρ ^ (2 * k + 1)) x = (ρ ^ (k + 1)) ((ρ ^ k) x) := by rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
        _ = (ρ ^ (k + 1)) ((ρ ^ (-k - 1)) x) := by rw [h1]
        _ = x := by rw [← Equiv.Perm.mul_apply, ← zpow_add, show k + 1 + (-k - 1) = 0 by ring, zpow_zero, Equiv.Perm.one_apply]
    have h3 : ((minimalPeriod ρ x : ℕ) : ℤ) ∣ 2 * k + 1 := by
      have h4 : ∀ j : ℕ, (ρ ^ (j : ℤ)) x = x → minimalPeriod ρ x ∣ j := fun j hj => by
        refine IsPeriodicPt.minimalPeriod_dvd ?_
        rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← zpow_natCast]; exact hj
      rcases le_total 0 (2 * k + 1) with h5 | h5
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h5
        rw [hj]; rw [hj] at h2; exact_mod_cast h4 j h2
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(2 * k + 1) by omega)
        rw [← dvd_neg, hj]
        have h6 : (ρ ^ (j : ℤ)) x = x := by
          rw [← hj]
          calc (ρ ^ (-(2 * k + 1))) x = (ρ ^ (-(2 * k + 1))) ((ρ ^ (2 * k + 1)) x) := by rw [h2]
            _ = x := by rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
        exact_mod_cast h4 j h6
    obtain ⟨a, ha⟩ := heven
    rw [ha] at h3
    obtain ⟨b, hb⟩ := h3
    have h7 := congrArg (· % 2) hb
    push_cast at h7
    rw [show ((a : ℤ) + a) * b = 2 * (a * b) by ring] at h7
    omega
  have hO2 : ∀ v ∈ O, n v ∈ O ∧ m v ∈ O := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨_, ((key x hx k).1).symm⟩, ⟨_, ((key x hx k).2).symm⟩⟩
  have hxO : x ∈ O := ⟨0, by rw [zpow_zero, Equiv.Perm.one_apply]⟩
  refine ⟨fun v => if v ∈ O then n v else m v, ⟨fun v => ?_, fun v hv => ?_⟩, fun v hv => ?_, x, hx, ?_⟩
  · by_cases hvO : v ∈ O
    · rw [ite_eq_left hvO, ite_eq_left (hO2 v hvO).1, hn.invol]
    · have h1 : m v ∉ O := fun h1 => hvO (by have := (hO2 _ h1).2; rwa [hm.invol] at this)
      rw [ite_eq_right hvO, ite_eq_right h1, hm.invol]
  · by_cases hvO : v ∈ O
    · rw [ite_eq_left hvO] at hv ⊢; exact hn.adj v hv
    · rw [ite_eq_right hvO] at hv ⊢; exact hm.adj v hv
  · change (if v ∈ O then n v else m v) ≠ v
    by_cases hvO : v ∈ O
    · rw [ite_eq_left hvO]; exact hO1 v hvO
    · rw [ite_eq_right hvO]; exact hv
  · change (if x ∈ O then n x else m x) ≠ x
    rw [ite_eq_left hxO]; exact hO1 x hxO

end Paper10
