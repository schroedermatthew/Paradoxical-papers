import InvariantSampling.Binary
import InvariantSampling.Criterion

/-!
# Section 6. Positions of the ones on the recurrent binary space

The first one has index zero. We use the category argument of Section 3 to test
Borel clocks on binary sequences. Above a sufficiently long prefix the signals of
Menus.Clock can prescribe arbitrary binary strings. Infinitely many zeros and ones
are residual requirements, as is exceeding any specified sequence of deadlines.
-/

namespace InvariantSampling.Binary

open Set Filter
open scoped Classical
noncomputable section

private lemma next_exists (x : Space) (a : ℕ) : ∃ i, a ≤ i ∧ x.val i = true :=
  frequently_atTop.mp (x.property true) a

/-- The first occurrence of a one at or after position a. -/
def nextOne (x : Space) (a : ℕ) : ℕ := Nat.find (next_exists x a)

lemma nextOne_spec (x : Space) (a : ℕ) :
    a ≤ nextOne x a ∧ x.val (nextOne x a) = true :=
  Nat.find_spec (next_exists x a)

lemma nextOne_min (x : Space) {a i : ℕ} (ha : a ≤ i) (hi : x.val i = true) :
    nextOne x a ≤ i := Nat.find_min' (next_exists x a) ⟨ha,hi⟩

private lemma measurable_next {a : Space → ℕ} (ha : Measurable a) :
    Measurable (fun x => nextOne x (a x)) := by
  refine measurable_find (p := fun x i => a x ≤ i ∧ x.val i = true)
    (fun x => next_exists x (a x)) (fun i => ?_)
  have hi : Measurable (fun x : Space => x.val i) := measurable_subtypeVal.eval
  exact ((to_countable {j : ℕ | j ≤ i}).measurableSet.preimage ha).inter
    (measurableSet_eq.preimage hi)

/-- Section 6. The zero-based position of the (n+1)-st one. -/
def u : ℕ → Space → ℕ :=
  Nat.rec (fun x => nextOne x 0) fun _ prev x => nextOne x (prev x + 1)

theorem measurable_u (n : ℕ) : Measurable (u n) := by
  induction n with
  | zero => exact measurable_next (a := fun _ => 0) measurable_const
  | succ n ih =>
    have h : Measurable (fun x => u n x + 1) :=
      (measurable_of_countable (fun i : ℕ => i+1)).comp ih
    exact measurable_next h

theorem u_one (n : ℕ) (x : Space) : x.val (u n x) = true := by
  cases n with
  | zero => exact (nextOne_spec x 0).2
  | succ n => exact (nextOne_spec x (u n x + 1)).2

theorem u_strict (x : Space) : StrictMono (fun n => u n x) :=
  strictMono_nat_of_lt_succ fun n => (nextOne_spec x (u n x + 1)).1

theorem le_u (n : ℕ) (x : Space) : n ≤ u n x := (u_strict x).id_le n

/-- No one is skipped, so the increasing sequence u lists exactly those positions. -/
theorem u_exhausts (x : Space) (i : ℕ) : x.val i = true ↔ ∃ n, u n x = i := by
  constructor
  · intro hi
    by_contra h
    have lt (n : ℕ) : u n x < i := by
      have hn : u n x ≠ i := fun e => h ⟨n,e⟩
      induction n with
      | zero => exact lt_of_le_of_ne (nextOne_min x (Nat.zero_le i) hi) hn
      | succ n ih =>
        have he := ih (fun e => h ⟨n,e⟩)
        exact lt_of_le_of_ne (nextOne_min x (show u n x+1 ≤ i from he) hi) hn
    exact (lt i).not_ge (le_u i x)
  · rintro ⟨n,rfl⟩
    exact u_one n x

open InvariantSampling.Menus

private def bits (z : Clock.Space) (i : ℕ) : Bool := decide (Clock.Signal i (z i))

private lemma measurable_bits : Measurable bits := by
  apply Measurable.of_eval
  intro i
  have ev : Measurable (fun z : Clock.Space => z i) := measurable_id.eval
  exact (measurable_of_countable (fun s : Row Clock.one i =>
    decide (Clock.Signal i s))).comp ev

/-- In any basic region we can impose a prescribed bit throughout a new finite
interval, with its end chosen as a function of its beginning. -/
private lemma interval_dense (b : Bool) (f : ℕ → ℕ) (N : ℕ) :
    DenseTest (fun z : Clock.Space =>
      ∃ n, N ≤ n ∧ ∀ i, n ≤ i → i ≤ f n → bits z i = b) := by
  intro c
  let n := N + c.len + 2*c.req.card + 1
  have hn : c.len ≤ n := by unfold n; omega
  obtain ⟨z,hz,hs⟩ := Clock.prescribe c n hn (by unfold n; omega) (fun _ => b = true)
  let d : Box Clock.one := ⟨n+f n+1,z,c.req,c.small.trans (by omega)⟩
  refine ⟨d,refines_of hz (by change c.len ≤ n+f n+1; omega)
    (fun _ h => h) (fun _ _ => rfl), ?_⟩
  intro y hy
  refine ⟨n,by unfold n; omega,fun i hi hi' => ?_⟩
  have he : y i = z i := hy.1 i (show i < n+f n+1 by omega)
  unfold bits
  rw [he]
  simp [hs i hi]

private def good (z : Clock.Space) : Prop := ∀ b : Bool, ∃ᶠ i in atTop, bits z i = b

private lemma residual_good : Residual good := by
  apply residual_countable
  intro b
  refine (residual_all fun N => (interval_dense b id N).residual).mono ?_
  intro z hz
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hb⟩ := hz N
  exact ⟨n,hn,hb n le_rfl le_rfl⟩

private lemma tail_bits {x y : Clock.Space} (h : SameTail x y) :
    SameTail (bits x) (bits y) :=
  h.mono fun n he => by simp only [bits,he]

private lemma good_tail {x y : Clock.Space} (h : SameTail x y) (hx : good x) : good y :=
  fun b => ((hx b).and_eventually (tail_bits h)).mono
    (fun _ he => he.2.symm.trans he.1)

/-- On the meager exceptional set use a single fixed recurrent sequence. -/
private def decode (x₀ : Space) (z : Clock.Space) : Space :=
  ⟨if good z then bits z else x₀.val,by
    by_cases h : good z
    · simpa only [h,↓reduceIte] using (show ∀ b : Bool, ∃ᶠ i in atTop, bits z i = b from h)
    · simpa only [h,↓reduceIte] using x₀.property⟩

private lemma decode_good (x₀ : Space) {z : Clock.Space} (hz : good z) :
    (decode x₀ z).val = bits z := by simp [decode,hz]

private lemma measurable_decode (x₀ : Space) : Measurable (decode x₀) := by
  have h : MeasurableSet {z | good z} := measurable_recurrent.preimage measurable_bits
  exact (Measurable.ite h measurable_bits (measurable_const (a := x₀.val))).subtype_mk

private lemma decode_tail (x₀ : Space) (x y : Clock.Space) (h : SameTail x y) :
    E.r (decode x₀ x) (decode x₀ y) := by
  by_cases hx : good x
  · have hy := good_tail h hx
    change ∀ᶠ i in atTop, (decode x₀ x).val i = (decode x₀ y).val i
    rw [decode_good x₀ hx,decode_good x₀ hy]
    exact tail_bits h
  · have hy : ¬good y := fun h' => hx (good_tail (x := y) (y := x)
      (h.mono fun _ e => e.symm) h')
    have e : decode x₀ x = decode x₀ y := by
      apply Subtype.ext
      simp [decode,hx,hy]
    exact e ▸ E.refl _

/-- Section 6. A proposed invariant clock is coordinatewise constant on a
residual set. A sufficiently long string of zeros forces the next missed bound. -/
theorem no_bound : ¬ Bounded E u := by
  rintro ⟨H,hm,hi,hb⟩
  obtain ⟨z₀,h₀⟩ := residual_good.exists
  let x₀ : Space := ⟨bits z₀,h₀⟩
  choose f hf using fun n => coordinate_constant
    ((hm n).comp (measurable_decode x₀)) (fun x y h => hi n _ _ (decode_tail x₀ x y h))
  obtain ⟨z,hz,hh,hd⟩ := (residual_good.and ((residual_all hf).and
    (residual_all fun N => (interval_dense false f N).residual))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb (decode x₀ z))
  obtain ⟨n,hn,hn'⟩ := hd N
  have hup : u n (decode x₀ z) ≤ f n := (hN n hn).trans_eq (hh n)
  have hzero := hn' _ (le_u n _) hup
  have hone := u_one n (decode x₀ z)
  rw [decode_good x₀ hz,hzero] at hone
  exact Bool.false_ne_true hone

end
end InvariantSampling.Binary
