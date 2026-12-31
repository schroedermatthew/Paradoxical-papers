import Paper7.CappedCone

/-! # Paper 7, §7.6. The pointed countable cone

An order-reflecting additive embedding preserves the entire comparison
table on multiples of the selected generator. We derive both the
perforation witness and the exact threshold from this table.
-/

open Set Function
namespace Paper7.Capped
variable {n : ℕ} {M : Type} [AddCommMonoid M]

structure Reflects (e : Seed n →+ M) : Prop where
  inj : Injective e
  order : ∀ x y, Below (e x) (e y) ↔ Below x y

theorem Unitary.reflects {e : Seed n →+ M} (h : Unitary e) : Reflects e :=
  ⟨h.inj,h.order⟩

theorem Reflects.restrict {e : Seed n →+ M} (h : Reflects e) (S : AddSubmonoid M)
    (inc : ∀ x, e x ∈ S) : Reflects (e.codRestrict S inc) := by
  refine ⟨fun _ _ p => h.inj (congrArg Subtype.val p),fun x y => ?_⟩
  constructor
  · rintro ⟨z,p⟩
    exact (h.order x y).mp ⟨z.val,congrArg Subtype.val p⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(e.codRestrict S inc) z,(map_add _ _ _).symm⟩

structure Spectrum (n : ℕ) (u : M) : Prop where
  order : ∀ i j : ℕ, Below (i • u) (j • u) ↔ i ≤ j ∨ n ≤ j
  equality : ∀ i j : ℕ, i • u = j • u ↔ min i n = min j n

theorem Reflects.spectrum {e : Seed n →+ M} (h : Reflects e) :
    Spectrum n (e (Seed.gen n)) := by
  constructor
  · intro i j
    rw [← map_nsmul,← map_nsmul,h.order,Seed.multiples,Seed.multiples,Seed.order]
    change min i n ≤ min j n ↔ _
    omega
  · intro i j
    rw [← map_nsmul,← map_nsmul,h.inj.eq_iff,Seed.multiples,Seed.multiples]
    exact ⟨congrArg Seed.val,fun p => Seed.ext p⟩

variable {u : M}

theorem Spectrum.threshold (h : Spectrum n u) (k : ℕ) :
    (Below ((k+1) • u) (k • u) ↔ n ≤ k) ∧ ((k+1) • u = k • u ↔ n ≤ k) := by
  rw [h.order,h.equality]
  omega

theorem Spectrum.nonzero (h : Spectrum n u) (hn : 2 ≤ n) : u ≠ 0 := by
  intro e
  have ne := h.equality 1 0
  rw [one_nsmul,zero_nsmul] at ne
  have := ne.mp e
  omega

theorem Spectrum.perforation (h : Spectrum n u) (hn : 2 ≤ n) :
    Below ((n+1) • (2 • u)) (n • u) ∧ ¬ Below (2 • u) u := by
  constructor
  · rw [← mul_nsmul,h.order]
    exact Or.inr le_rfl
  · have k := h.order 2 1
    rw [one_nsmul] at k
    exact fun p => by have := k.mp p; omega

theorem Spectrum.failure (h : Spectrum n u) (hn : 2 ≤ n) : ¬ AlmostUnperforated M :=
  fun au => (h.perforation hn).2 (au _ _ n (by omega) (h.perforation hn).1)

structure Pointed (u : M) : Prop extends Cone M where
  failure : ¬ AlmostUnperforated M
  nonzero : u ≠ 0
  unit : OrderUnit u
  twice : ∃ v, v ≠ 0 ∧ OrderUnit v ∧ u = 2 • v

theorem Spectrum.pointed (h : Spectrum n u) (hn : 2 ≤ n) (c : Cone M) : Pointed u := by
  have nz := h.nonzero hn
  obtain ⟨v,hv⟩ := c.halves u
  have ne : v ≠ 0 := by
    intro e
    rw [e,zero_add] at hv
    exact nz hv.symm
  exact ⟨c,h.failure hn,nz,c.simple u nz,⟨v,ne,c.simple v ne,hv.symm.trans (two_nsmul v).symm⟩⟩

theorem countable_seed (hn : 2 ≤ n) (c : Cone M) {e : Seed n →+ M} (h : Reflects e) :
    ∃ (S : AddSubmonoid M) (j : Seed n →+ S),
      Countable S ∧ (∀ a, (j a).val = e a) ∧ Reflects j ∧
      Pointed (j (Seed.gen n)) ∧ Spectrum n (j (Seed.gen n)) := by
  obtain ⟨S,small,sub,cone⟩ := c.countable (range e) (countable_range e)
  have inc : ∀ a, e a ∈ S := fun a => sub (mem_range_self _)
  have r := h.restrict S inc
  exact ⟨S,e.codRestrict S inc,small,fun _ => rfl,r,r.spectrum.pointed hn cone,r.spectrum⟩

end Paper7.Capped