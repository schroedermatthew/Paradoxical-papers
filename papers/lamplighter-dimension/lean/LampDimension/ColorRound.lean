import LampDimension.BorelRates
import LampDimension.BlockChoices

/-! # §2. Borel choice for every block of one color -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace X]
variable [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
  (ν : Measure L) [IsProbabilityMeasure ν] {U V B : X → Finset X}
  {A : X → (X → L) → Prop}

variable [StandardBorelSpace X]

omit [MeasurableSingletonClass L] [Fintype L] [Nonempty L] [StandardBorelSpace X] in
theorem measurable_change {c : X → ℕ} (mc : Measurable c) (n : ℕ)
    {v a : X → L} (mv : Measurable v) (ma : Measurable a) :
    Measurable (changeOn c n v a) := Measurable.ite (mc.eq measurable_const).setOf ma mv

/-- When a support meets color n, it meets just one of its blocks.
All the choices on this block can be read from one integer. -/
theorem one_stage (hU : Listed U) (hV : Listed V) (hB : Listed B)
    (rev : ∀ x y, y ∈ U x ↔ x ∈ V y) (owns : ∀ x, x ∈ B x)
    (same : ∀ x y, y ∈ B x → B y = B x)
    (loc : ∀ x f g, EqOn f g ↑(U x) → (A x f ↔ A x g))
    (ma : ∀ f, Measurable f → Measurable fun x => A x f)
    {N : ℕ} (pn : 0 < N) (degree : ∀ x, ((U x).biUnion V).card ≤ N)
    (p : Palette U B) (n : ℕ) {v : X → L} (mv : Measurable v) :
    ∃ w : X → L, Measurable w ∧ (∀ z, p.hue z ≠ n → w z = v z) ∧
      ∀ x, rate ν A p.hue (n+1) w x ≤
        (if ∃ y ∈ U x, p.hue y = n then 4*(N:ℝ) else 1) * rate ν A p.hue n v x := by
  let E (z : X) := (B z).biUnion V
  have events : Listed E := hB.biUnion hV
  obtain ⟨d,md,cover⟩ := vectors (L := L) p.mt
  let ok (i : ℕ) (z : X) := ∀ x ∈ E z,
    after ν A p.hue n v x (d i) ≤ 4*N*rate ν A p.hue n v x
  have test (i) : MeasurableSet {z | ok i z} := by
    have r := measurable_rate ν loc hU ma p n mv
    have t := measurable_rate ν loc hU ma p (n+1) (measurable_change p.mh n mv (md i))
    exact (events.each measurable_id (fun _ x =>
      after ν A p.hue n v x (d i) ≤ 4*N*rate ν A p.hue n v x)
        (fun _ g => (measurableSet_le (t.comp g) (measurable_const.mul (r.comp g))).mem)).setOf
  let valid (i) (z) := p.hue z ≠ n ∨ ok i z
  have ex (z : X) : ∃ i, valid i z := by
    by_cases e : p.hue z = n
    swap
    · exact ⟨0,.inl e⟩
    obtain ⟨a,ha⟩ := finite_choices ν rev loc pn degree p.hue n v (E z)
    obtain ⟨i,di⟩ := cover _ (p.onBlock z) a
    refine ⟨i,.inr (fun x hx => ?_)⟩
    refine le_trans (le_of_eq (after_local ν p.hue loc n v x (d i) a ?_)) (ha x hx)
    intro y hy
    obtain ⟨u,r,t⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨l,b⟩ := Finset.mem_filter.mp hy
    have eq := p.separate x y u l ((rev _ _).mpr t) (b.trans ((p.same z u r).trans e).symm)
    exact di (by rw [← same z u r,← eq]; exact owns y)
  let k (z) := Nat.find (ex z)
  have mk (i) : MeasurableSet {z | valid i z} :=
    ((p.mh.eq measurable_const).not.or (test i).mem).setOf
  have constant {y z} (e : B y = B z) : k y = k z := by
    have he : p.hue y = p.hue z := p.same z y (by rw [← e]; exact owns _)
    have eq (i) : valid i y ↔ valid i z := by simp only [valid,ok,E,e,he]
    exact le_antisymm (Nat.find_min' (ex y) ((eq _).mpr (Nat.find_spec (ex z))))
      (Nat.find_min' (ex z) ((eq _).mp (Nat.find_spec (ex y))))
  let a (z) := d (k z) z
  have m : Measurable a := Measurable.find (f := d) (p := valid) md mk ex
  refine ⟨changeOn p.hue n v a,measurable_change p.mh n mv m,
    fun _ h => ite_eq_right h,?_⟩
  intro x
  split
  · rename_i hit
    obtain ⟨z,hz,h⟩ := hit
    have b := (show valid (k z) z from Nat.find_spec (ex z)).resolve_left (not_not.mpr h)
    refine le_trans (le_of_eq (after_local ν p.hue loc n v x a (d (k z)) ?_))
      (b x (Finset.mem_biUnion.mpr ⟨z,owns z,(rev _ _).mp hz⟩))
    intro y hy
    obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
    exact congrArg (fun i => d i y) (constant (p.separate x y z hy hz (ey.trans h.symm)))
  rename_i miss
  rw [one_mul]
  exact (after_miss ν p.hue loc n v x a miss).le

end LampDimension.Local
