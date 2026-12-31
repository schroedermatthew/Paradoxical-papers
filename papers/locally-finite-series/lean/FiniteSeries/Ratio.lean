import FiniteSeries.FC

/-! # §1. The order in a quotient and the lower-limit formulation of (1) -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

theorem tower_mono (a : ℕ) : Monotone (tower a) := monotone_nat_of_le_succ fun i => by
  rw [tower]
  exact Nat.lt_two_pow_self.le

theorem height (a : ℕ) : ∃ n, a ≤ tower 1 n := ⟨a,(Nat.le_add_left _ _).trans (base_le 1 a)⟩

/-- Number of binary logarithms to get to at most one, characterized by
the least height of a tower dominating the argument. Also zero at zero. -/
def logStar (a : ℕ) := Nat.find (height a)

theorem star_le {a n : ℕ} : logStar a ≤ n ↔ a ≤ tower 1 n :=
  ⟨fun h => (Nat.find_spec (height a)).trans (tower_mono 1 h),
    fun h => Nat.find_min' (height a) h⟩

theorem star_mono : Monotone logStar := fun _ _ h =>
  star_le.mpr (h.trans (star_le.mp le_rfl))

/-- The lower limit is zero in reciprocal-integer thresholds.
Arbitrarily large indices are required for every threshold. -/
def Ratio (f : ℕ → ℕ) := ∀ p m : ℕ, ∃ n ≥ m, p * logStar (f n) ≤ n

theorem ratio_iff {f : ℕ → ℕ} (h : Monotone f) :
    Ratio f ↔ ∀ p m : ℕ, ∃ n ≥ m, f (p*n) ≤ tower 1 n := by
  constructor
  · intro r p m
    obtain ⟨i,l,b⟩ := r p (p*m)
    let n := max m (logStar (f i))
    have c : p*n ≤ i := by
      unfold n
      rcases le_total m (logStar (f i)) with a|a
      · rwa [max_eq_right a]
      rwa [max_eq_left a]
    exact ⟨n,le_max_left ..,(h c).trans (star_le.mp (le_max_right ..))⟩
  intro r p m
  obtain ⟨n,l,b⟩ := r (p+1) m
  exact ⟨(p+1)*n,l.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_succ _) (star_le.mpr b)⟩

def orderMod (N : Subgroup G) [N.Normal] (E : Subgroup G) :=
  (QuotientGroup.mk' N '' (↑E : Set G)).ncard

theorem reps_iff (N : Subgroup G) [N.Normal] (E : Subgroup G)
    (f : (↑E : Set G).Finite) (k : ℕ) :
    orderMod N E ≤ k ↔ ∃ Y : Finset G, Reps E N Y ∧ Y.card ≤ k := by
  let ρ := QuotientGroup.mk' N
  have a := f.image ρ
  constructor
  · intro h
    obtain ⟨Y,r,b⟩ := represent E a.toFinset (ρ := ρ)
      (fun x e => a.mem_toFinset.mpr (mem_image_of_mem ρ e))
    rw [show ρ.ker = N from QuotientGroup.ker_mk' _] at r
    exact ⟨_,r,b.trans (by rw [← Set.ncard_eq_toFinset_card _ a];exact h)⟩
  rintro ⟨Y,r,b⟩
  have s : ρ '' (↑E : Set G) ⊆ ρ '' (↑Y : Set G) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,v⟩ := r.2 _ hx
    exact ⟨y,hy,(QuotientGroup.eq_iff_div_mem.mpr (by rw [div_eq_mul_inv];exact v)).symm⟩
  exact (Set.ncard_le_ncard s (Y.finite_toSet.image ρ)).trans
    ((Set.ncard_image_le Y.finite_toSet).trans (by simpa using b))

theorem gen_finite {Q : Type} [Group Q] {π : G →* Q} (loc : LocallyFinite π)
    {M : Subgroup G} (s : M ≤ π.ker) {U : Finset G} (u : ∀ g ∈ U, g ∈ M)
    (S : Alphabet G) (i : ℕ) : (↑(Gen U S i) : Set G).Finite := by
  apply loc _ (err_finite U S i)
  rintro _ ⟨w,_,g,h,rfl⟩
  exact Subgroup.Normal.conj_mem _ (s (u _ h)) _

/-- Exactly (1) in the integer formulation, with the order of the
image of D in the quotient, not an auxiliary width. -/
theorem slow_iff {Q : Type} [Group Q] {π : G →* Q} (loc : LocallyFinite π)
    {M : Subgroup G} (s : M ≤ π.ker) (N : Subgroup G) [N.Normal] :
    Slow N M ↔ ∀ (U : Finset G), (∀ g ∈ U, g ∈ M) → ∀ S : Alphabet G,
      Ratio (fun i => orderMod N (Gen U S i)) := by
  have e (U : Finset G) (u : ∀ g ∈ U, g ∈ M) (S : Alphabet G) :
      Ratio (fun i => orderMod N (Gen U S i)) ↔
      ∀ p m, ∃ n ≥ m, ∃ Y, Reps (Gen U S (p*n)) N Y ∧ Y.card ≤ tower 1 n := by
    have h : Monotone (fun i => orderMod N (Gen U S i)) := fun i j l =>
      Set.ncard_le_ncard (Set.image_mono (gen_mono U S l))
        ((gen_finite loc s u S j).image _)
    rw [ratio_iff h]
    simp only [reps_iff N _ (gen_finite loc s u S _)]
  exact ⟨fun r U u S => (e U u S).mpr (r U u S),fun r U u S => (e U u S).mp (r U u S)⟩

end Paint
end FiniteSeries
