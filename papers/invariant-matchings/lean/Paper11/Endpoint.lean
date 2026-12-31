import Paper11.LemmaOne
import Paper11.TableTest

/-!
# Paper 11: the endpoint for the table test (Section 3.2)

At `k = h ^ (2 m)` constant values on each interface pass every allowed star, but `k` can be a missing count. So the strict bound in the finite test is sharp for this test.
-/

namespace Paper11

open Set Paper3 PartialForests BlockTreeSpec

/-- **The endpoint for the table test**: at `k = h ^ (2 m)` the constants `x_j = (k - h ^ (2 j)) / d` and `y_j = (k + h ^ (2 j + 1)) / d` form a table. Every star passes, whatever its
vectors. -/
theorem endpoint_table (p : Par) (s : Bool) : ∃ T : Table p s (p.h ^ (2 * p.m)), (∀ j c v, T.x j c v = endX p.h p.m j.1) ∧ ∀ j c v, T.y j c v = endY p.h p.m j.1 := by
  have hd := p.three_le
  have hdh : p.d = p.h + 1 := by change p.d = p.d - 1 + 1; omega
  obtain ⟨h1, h2, h3, h4, -⟩ := endpoint (h := p.h) (m := p.m) (by change 1 ≤ p.d - 1; omega)
  have hcard : ∀ a : Fin p.d, (Finset.univ.erase a).card = p.h := fun a => by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨fun j _ _ => endX p.h p.m j.1, fun j _ _ => endY p.h p.m j.1, fun _ _ _ => ?_, fun j _ _ _ _ a => ?_, fun j _ _ _ _ a => ?_⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc p.d * endX p.h p.m 0 = (p.h + 1) * endX p.h p.m 0 := by rw [← hdh]
      _ ≤ _ := by omega
  · rw [Finset.sum_const, hcard, smul_eq_mul]
    exact (h3 j.1 j.2).ge
  · rw [Finset.sum_const, hcard, smul_eq_mul]
    refine le_trans ?_ (h4 j.1 j.2).le
    by_cases hj : j.1 + 1 < p.m
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]; exact Nat.add_le_add_left (Nat.zero_le _) _

/-- The monoid of the multiples of `d` and all numbers above `k`. -/
def endMonoid (d k : ℕ) : AddSubmonoid ℕ where
  carrier := {n | d ∣ n ∨ k < n}
  zero_mem' := Or.inl (dvd_zero d)
  add_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (dvd_add ha hb)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

theorem mem_endMonoid {d k n : ℕ} : n ∈ endMonoid d k ↔ d ∣ n ∨ k < n := Iff.rfl

theorem mem_multiples_iff_dvd {d n : ℕ} : n ∈ AddSubmonoid.multiples d ↔ d ∣ n := by
  rw [AddSubmonoid.mem_multiples_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩, fun ⟨c, hc⟩ => ⟨c, by rw [hc, smul_eq_mul, mul_comm]⟩⟩

/-- **The monoids of the endpoint**: `M = d ℕ` and `T₀ = T₁ = M ∪ {k + 1, k + 2, …}` with `k = h ^ (2 m)`. The hypotheses of Theorem A hold, `q = 1`, `k ≡ 1` modulo `d`, and `k` is a
missing count. -/
theorem endpoint_monoids {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    Admissible d (AddSubmonoid.multiples d) (endMonoid d ((d - 1) ^ (2 * m))) (endMonoid d ((d - 1) ^ (2 * m))) ∧ mgcd (endMonoid d ((d - 1) ^ (2 * m))) = 1 ∧
      (d - 1) ^ (2 * m) % d = 1 ∧ (d - 1) ^ (2 * m) ∉ endMonoid d ((d - 1) ^ (2 * m)) := by
  have hmul : ∀ t ∈ endMonoid d ((d - 1) ^ (2 * m)), (d - 1) * t ∈ endMonoid d ((d - 1) ^ (2 * m)) := fun t ht => by
    rcases ht with ht | ht
    · exact Or.inl (Dvd.dvd.mul_left ht _)
    · exact Or.inr (ht.trans_le (Nat.le_mul_of_pos_left t (by omega)))
  have h1 : (d - 1) ^ (2 * m) % d = 1 := by
    obtain ⟨-, -, -, -, h2⟩ := endpoint (h := d - 1) (m := m) (by omega)
    rw [show d - 1 + 1 = d by omega] at h2
    obtain ⟨c, hc⟩ := h2
    have h3 : 1 ≤ (d - 1) ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
    have h4 : (d - 1) ^ (2 * m) = 1 + d * c := by omega
    rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨mem_multiples_iff_dvd.2 dvd_rfl, fun n hn => ⟨Or.inl (mem_multiples_iff_dvd.1 hn), Or.inl (mem_multiples_iff_dvd.1 hn)⟩, hmul, hmul⟩, ?_, h1, ?_⟩
  · have h2 : mgcd (endMonoid d ((d - 1) ^ (2 * m))) ∣ (d - 1) ^ (2 * m) + 1 := mgcd_dvd (Or.inr (by omega))
    have h3 : mgcd (endMonoid d ((d - 1) ^ (2 * m))) ∣ (d - 1) ^ (2 * m) + 1 + 1 := mgcd_dvd (Or.inr (by omega))
    exact Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h3)
  · rintro (h2 | h2)
    · have h3 := Nat.mod_eq_zero_of_dvd h2; omega
    · exact lt_irrefl _ h2

/-- **The strict bound is sharp for the table test.** For every `d ≥ 3` and `m ≥ 1` there are monoids with the hypotheses of Theorem A and `q = 1`, and generator vectors, such that a table
exists for the missing count `h ^ (2 m)`. -/
theorem endpoint_sharp {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) : ∃ (M T : AddSubmonoid ℕ) (p : Par), p.d = d ∧ p.m = m ∧ Admissible d M T T ∧ mgcd T = 1 ∧
    AddSubmonoid.closure (range p.g) = M ∧ (∀ s, AddSubmonoid.closure (range (p.av s)) = T) ∧ p.Fits (fun _ => T) ∧ (d - 1) ^ (2 * m) ∉ T ∧
      ∀ s, Nonempty (Table p s ((d - 1) ^ (2 * m))) := by
  obtain ⟨h1, h2, -, h3⟩ := endpoint_monoids hd m
  have hd0 : 0 < d := by omega
  have hT : d ∈ endMonoid d ((d - 1) ^ (2 * m)) := Or.inl dvd_rfl
  have hg := (closure_genVec hd0 hT).2
  have hM := (closure_genVec hd0 h1.d_mem).2
  let p : Par := ⟨d, hd, m, hm, genVec d (endMonoid d ((d - 1) ^ (2 * m))), genVec d (endMonoid d ((d - 1) ^ (2 * m))), genVec d (AddSubmonoid.multiples d)⟩
  have hav : ∀ r, genVec d (endMonoid d ((d - 1) ^ (2 * m))) r ∈ endMonoid d ((d - 1) ^ (2 * m)) := fun r => by
    have h4 : genVec d (endMonoid d ((d - 1) ^ (2 * m))) r ∈ AddSubmonoid.closure (range (genVec d (endMonoid d ((d - 1) ^ (2 * m))))) := AddSubmonoid.subset_closure ⟨r, rfl⟩
    rwa [hg] at h4
  have hgr : ∀ r, genVec d (AddSubmonoid.multiples d) r ∈ AddSubmonoid.multiples d := fun r => by
    have h4 : genVec d (AddSubmonoid.multiples d) r ∈ AddSubmonoid.closure (range (genVec d (AddSubmonoid.multiples d))) := AddSubmonoid.subset_closure ⟨r, rfl⟩
    rwa [hM] at h4
  exact ⟨AddSubmonoid.multiples d, endMonoid d ((d - 1) ^ (2 * m)), p, rfl, rfl, h1, h2, hM, fun s => by cases s <;> exact hg,
    ⟨fun _ => hT, hav, hav, fun _ r => (h1.le (hgr r)).1, fun _ => h1.mul_zero⟩, h3, fun s => ⟨(endpoint_table p s).choose⟩⟩

end Paper11
