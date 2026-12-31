import Mathlib.Algebra.Order.Sub.Prod
import Paper2.Routes

noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I]
  {G : Graph V I} {A B T D E : V → ℕ}

/-- Remove the common summand using both explicit complements. -/
theorem absorb_both (h : G.Route (A+T) (B+T))
    (ha : G.Route A (A+T+D)) (hb : G.Route B (B+T+E)) : G.Route A B := by
  have hd : IsLocallyConstant D := by
    have he : D = (A+T+D) - (A+T) := by simp
    rw [he]
    exact ha.lc.2.comp₂ h.lc.1 (· - ·)
  have he : IsLocallyConstant E := by
    have hf : E = (B+T+E) - (B+T) := by simp
    rw [hf]
    exact hb.lc.2.comp₂ h.lc.2 (· - ·)
  have ht : IsLocallyConstant T := by
    have hf : T = (A+T) - A := by simp
    rw [hf]
    exact h.lc.1.comp₂ ha.lc.1 (· - ·)
  have p := ha.trans (h.add (.refl hd))
  have q := hb.trans (h.symm.add (.refl he))
  have r := p.trans ((q.add (.refl ht)).add (.refl hd))
  have s := q.trans ((ha.add (.refl ht)).add (.refl he))
  have eq : A + T + E + T + D = A + T + D + T + E := by ac_rfl
  rw [eq] at r
  exact r.trans s.symm

theorem ProperlyInfinite.grow {S : Set V} (h : G.ProperlyInfinite S)
    (hS : IsClopen S) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ∃ D, G.Route (stack S k) (stack S k + stack S r + D) := by
  obtain ⟨D,hD⟩ := h
  have step (n : ℕ) (hn : 0 < n) : G.Route (stack S n) (stack S (n+1) + D) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [show m.succ + 1 = m+2 from rfl, stack_add _ m 2,
      show m.succ = m+1 from rfl,stack_add _ m 1,add_assoc]
    exact (Route.refl (G := G) (stack_lc hS m)).add hD
  induction r with
  | zero => exact ⟨0,by simpa using Route.refl (G := G) (stack_lc hS k)⟩
  | succ r ih =>
    obtain ⟨F,hF⟩ := ih
    rw [← stack_add] at hF
    have hfl : IsLocallyConstant F := by
      have he : F = (stack S (k+r) + F) - stack S (k+r) := by simp
      rw [he]
      exact hF.lc.2.comp₂ (stack_lc hS _) (· - ·)
    refine ⟨D + F,?_⟩
    rw [← stack_add, ← add_assoc, ← Nat.add_assoc]
    exact hF.trans ((step _ (by omega)).add (.refl hfl))

/-- The gcd is a finite integer combination of members of the monoid. A
positive degree ensures that the representing family cannot be empty. -/
theorem finite_bezout (M : AddSubmonoid ℕ) {d : ℕ} (hd : d ∈ M) (hd' : 0 < d) :
    ∃ t : Finset ℕ, t.Nonempty ∧ ↑t ⊆ (M : Set ℕ) ∧
      ∃ a : t → ℤ, ∑ i, a i * (i.val : ℤ) = (Nat.setGcd (M : Set ℕ) : ℤ) := by
  have h : (Nat.setGcd (M : Set ℕ) : ℤ) ∈ Ideal.span (((↑) : ℕ → ℤ) '' (M : Set ℕ)) := by
    rw [← Nat.span_singleton_setGcd]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨t, ht, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
  refine ⟨t, ?_, ht, a, by simpa only [smul_eq_mul] using ha⟩
  by_contra he
  have hzero : Nat.setGcd (M : Set ℕ) = 0 := by
    apply Int.ofNat_inj.mp
    rw [← ha, Finset.sum_eq_zero (fun i _ => (he ⟨i.val, i.property⟩).elim)]
    rfl
  have hdiv := Nat.setGcd_dvd_of_mem (show d ∈ (M : Set ℕ) from hd)
  rw [hzero, zero_dvd_iff] at hdiv
  exact hd'.ne' hdiv

/-- §2.3. Multiply a Bézout identity by the quotient and separate the
positive and negative terms. Both unsigned sums belong to the monoid. -/
theorem neighbors_in_monoid (M : AddSubmonoid ℕ) {d k : ℕ} (hd : d ∈ M)
    (hd' : 0 < d) (hk : Nat.setGcd (M : Set ℕ) ∣ k) :
    ∃ r, r ∈ M ∧ k+r ∈ M := by
  obtain ⟨t, _, ht, a, ha⟩ := finite_bezout M hd hd'
  obtain ⟨m, hm⟩ := hk
  let b := fun i => (m : ℤ) * a i
  have hb : ∑ i, b i * (i.val : ℤ) = (k : ℤ) := by
    simp only [b, mul_assoc, ← Finset.mul_sum, ha, hm, Nat.cast_mul]
    exact mul_comm _ _
  have hmem (u : t → ℕ) : (∑ i, u i * i.val) ∈ M :=
    M.sum_mem fun i _ => by simpa only [smul_eq_mul] using M.nsmul_mem (ht i.property) (u i)
  refine ⟨_, hmem (fun i => (-b i).toNat), ?_⟩
  have he : k + ∑ i, (-b i).toNat * i.val = ∑ i, (b i).toNat * i.val := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [← hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]
    exact congrArg (fun z : ℤ => z * i.val) (by omega)
  rw [he]
  exact hmem _

/-- Proposition 3. The positive direction uses proper infiniteness separately
on the two sides. No cancellation law is imposed on the type monoid. -/
theorem word_iff [CompactSpace V] {d : ℕ} (hd : G.Regular d) (hd' : 0 < d)
    (hl : G.ProperlyInfinite G.left) (hr : G.ProperlyInfinite G.leftᶜ) (k : ℕ) :
    k ∈ G.wordSpectrum ↔ Nat.setGcd (G.clopenSpectrum : Set ℕ) ∣ k := by
  refine ⟨word_dvd hd,fun hk => ?_⟩
  by_cases hk' : k = 0
  · rw [hk']; exact G.wordSpectrum.zero_mem
  have hp := Nat.pos_of_ne_zero hk'
  obtain ⟨r,ht,hu⟩ := neighbors_in_monoid _ (G.degree_mem hd) hd' hk
  have t : G.Route (stack G.left r) (stack G.leftᶜ r) := G.clopen_le_word ht
  have u : G.Route (stack G.left (k+r)) (stack G.leftᶜ (k+r)) := G.clopen_le_word hu
  rw [stack_add,stack_add] at u
  obtain ⟨D,hD⟩ := hl.grow G.left_clopen hp r
  obtain ⟨E,hE⟩ := hr.grow G.left_clopen.compl hp r
  have a := (Route.refl (G := G) hE.lc.1).add t.symm
  have he : IsLocallyConstant E := by
    have eq : E = (stack G.leftᶜ k + stack G.leftᶜ r + E) -
      (stack G.leftᶜ k + stack G.leftᶜ r) := by simp
    rw [eq]
    exact hE.lc.2.comp₂ a.lc.1 (· - ·)
  exact absorb_both (u.trans a) hD (hE.trans (a.add (.refl he)))

end Paper2.Graph
