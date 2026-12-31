import Paper5.ThresholdCone

/-!
# The monoid in the Ara–Exel argument of §3.3

Use the unscaled counter to represent the monoid on one generator with
relation q u = (q + k) u. Its equality test gives the necessary conditions.
To prove that there are no further relations, we check the universal
property by adding copies and iterating the defining relation.
-/

namespace Paper5.AEMonoid

abbrev M (q k : ℕ) := ↥(Model.counter q k)

def u (q k : ℕ) : M q k := ⟨Model.countMap q k 1, 1, trivial, rfl⟩

variable {q k : ℕ}

theorem cyclic (z : M q k) : ∃ n : ℕ, n • u q k = z := by
  obtain ⟨n, _, e⟩ := z.property
  refine ⟨n, (Model.counter q k).subtype_injective ?_⟩
  rw [map_nsmul]
  change n • Model.countMap q k 1 = z.val
  rw [← map_nsmul, smul_eq_mul, mul_one]
  exact e

/-- §3.3. The generator alone suffices for finite generation. -/
theorem fg (q k : ℕ) : AddMonoid.FG (M q k) := by
  refine AddMonoid.fg_iff.mpr ⟨{u q k}, top_unique ?_, Set.finite_singleton _⟩
  intro z _
  obtain ⟨n, rfl⟩ := cyclic z
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_singleton _)) n

theorem finite (hk : 0 < k) : Finite (M q k) := by
  have : NeZero k := ⟨hk.ne'⟩
  infer_instance

theorem conical (hq : 0 < q) (x y : M q k) (e : x + y = 0) : x = 0 ∧ y = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  exact Model.conical x y e

/-- §3.3. Distinct multiples agree exactly above the threshold and
in the same residue class. -/
theorem pattern (q k : ℕ) : Model.Pattern (u q k) q k :=
  (Model.Pattern.map (Model.counter q k).subtype
    (Model.counter q k).subtype_injective).mp Model.counts

theorem eq_iff (q k i j : ℕ) :
    i • u q k = j • u q k ↔ i = j ∨ q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i := by
  by_cases e : i = j
  · simp [e]
  · rw [pattern q k i j e, or_iff_right e]

theorem relation (q k : ℕ) : q • u q k = (q+k) • u q k :=
  (eq_iff q k q (q+k)).mpr (.inr ⟨le_rfl, Nat.le_add_right _ _, by simp⟩)

/-- §3.3. Every additive congruence containing q ≈ q+k contains all
equalities of the counter. Starting at the smaller count, add k as
often as required. -/
theorem descend {r : ℕ → ℕ → Prop} (hr : Equivalence r)
    (add : ∀ {a b : ℕ}, r a b → ∀ c : ℕ, r (a+c) (b+c))
    (h : r q (q+k)) {i j : ℕ} (e : i • u q k = j • u q k) : r i j := by
  rcases (eq_iff q k i j).mp e with rfl | ⟨hi, hj, hd⟩
  · exact hr.refl _
  have step (a : ℕ) (ha : q ≤ a) : r a (a+k) := by
    have he := add h (a-q)
    rwa [add_right_comm q k, Nat.add_sub_of_le ha] at he
  have ordered (a b : ℕ) (ha : q ≤ a) (hab : a ≤ b) (d : (k : ℤ) ∣ (b : ℤ) - a) :
      r a b := by
    rw [← Int.ofNat_sub hab, Int.natCast_dvd_natCast] at d
    obtain ⟨t, ht⟩ := d
    have iter (n : ℕ) : r a (a + k*n) := by
      induction n with
      | zero => simpa using hr.refl a
      | succ n ih =>
        rw [Nat.mul_succ, ← add_assoc]
        exact hr.trans ih (step _ (ha.trans (Nat.le_add_right _ _)))
    simpa only [← ht, Nat.add_sub_of_le hab] using iter t
  rcases le_total i j with le | le
  · exact ordered i j hi le hd
  · exact hr.symm (ordered j i hj le (by rw [← neg_sub]; exact dvd_neg.mpr hd))

variable {N : Type*} [AddCommMonoid N]

/-- §3.3. The monoid has precisely the presentation ⟨u | q u = (q+k) u⟩.
Every solution in a commutative monoid determines a unique homomorphism. -/
theorem presented (x : N) (h : q • x = (q+k) • x) :
    ∃! f : M q k →+ N, f (u q k) = x := by
  choose n hn using (cyclic (q := q) (k := k))
  have value (z : M q k) (a : ℕ) (e : a • u q k = z) : n z • x = a • x := by
    apply descend (r := fun i j => i • x = j • x) _ _ h ((hn z).trans e.symm)
    · exact ⟨fun _ => rfl, fun he => he.symm, fun he hf => he.trans hf⟩
    · intro i j e c
      rw [add_nsmul, add_nsmul, e]
  let f : M q k →+ N := {
    toFun z := n z • x
    map_zero' := (value 0 0 (zero_smul _ _)).trans (zero_smul _ _)
    map_add' := fun v w => by
      rw [← add_nsmul]
      apply value
      rw [add_nsmul, hn, hn] }
  have hu : f (u q k) = x := (value _ 1 (one_smul _ _)).trans (one_smul _ _)
  refine ⟨f, hu, fun g hg => AddMonoidHom.ext fun z => ?_⟩
  obtain ⟨a, rfl⟩ := cyclic z
  rw [map_nsmul, map_nsmul, hg, hu]

end Paper5.AEMonoid
