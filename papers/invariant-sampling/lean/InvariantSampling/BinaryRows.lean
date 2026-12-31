import InvariantSampling.Binary
import InvariantSampling.LocalChoice

/-! Section 6. Eventual equality on binary sequences with both bits recurring.
All finite prefixes occur on each fixed tail. Enumerating the prefixes gives
the Borel class enumeration, and averaging over a single length gives the
easy witness from the paper. -/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace InvariantSampling.Binary

/-- Agreement from the kth coordinate onward. -/
def tails (k : ℕ) : Setoid Space where
  r x y := ∀ n ≥ k, x.val n = y.val n
  iseqv := ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm,
    fun h g n hn => (h n hn).trans (g n hn)⟩

/-- Change the first k bits, with no restriction on the new prefix. -/
def replaceFirst (k : ℕ) (p : Fin k → Bool) (x : Space) : Space :=
  ⟨fun n => if h : n < k then p ⟨n,h⟩ else x.val n, fun b =>
    ((x.property b).and_eventually (eventually_ge_atTop k)).mono fun n h => by
      simpa only [dite_eq_right (not_lt.mpr h.2)] using h.1⟩

theorem measurable_replaceFirst (k : ℕ) (p : Fin k → Bool) :
    Measurable (replaceFirst k p) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro n
  by_cases h : n < k
  · simp only [dite_eq_left h]
    exact measurable_const
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply n).comp measurable_subtypeVal

theorem tails_replaceFirst (k : ℕ) (p : Fin k → Bool) (x : Space) :
    (tails k).r x (replaceFirst k p x) := by
  intro n hn
  simp [replaceFirst, not_lt.mpr hn]

theorem tails_iff (k : ℕ) (x y : Space) :
    (tails k).r x y ↔ ∃ p, replaceFirst k p x = y := by
  constructor
  · intro h
    refine ⟨fun i => y.val i, Subtype.ext (funext fun n => ?_)⟩
    by_cases hn : n < k
    · simp [replaceFirst,hn]
    · simpa [replaceFirst,hn] using h n (not_lt.mp hn)
  · rintro ⟨p,rfl⟩
    exact tails_replaceFirst _ _ _

theorem tails_borel (k : ℕ) :
    MeasurableSet {v : Space × Space | (tails k).r v.1 v.2} := by
  have m (n : ℕ) : Measurable (fun x : Space => x.val n) :=
    (measurable_pi_apply n).comp measurable_subtypeVal
  exact (Measurable.forall fun n => measurable_const.imp
    (((m n).comp measurable_fst).eq ((m n).comp measurable_snd))).setOf

/-- Increasing Borel exhaustion with finite classes, including equality at zero. -/
def exhaustion : FiniteExhaustion E where
  H := tails
  borel := tails_borel
  finite k x := (Set.finite_range (fun p => replaceFirst k p x)).subset
    fun y h => (tails_iff k x y).mp h
  inc _ _ _ h n hn := h n (Nat.le_of_succ_le hn)
  covers _ _ := eventually_atTop

private abbrev Word := Σ k : ℕ, Fin k → Bool

private theorem words : ∃ e : ℕ → Word, Function.Surjective e := by
  let : Nonempty Word := ⟨⟨0,fun _ => false⟩⟩
  exact exists_surjective_nat Word

/-- The identity, followed by all finite-prefix replacements with repetitions. -/
def enumeration : Enumeration E where
  T
    | 0 => id
    | i+1 => replaceFirst (words.choose i).1 (words.choose i).2
  meas i := by
    cases i with
    | zero => exact measurable_id
    | succ i => exact measurable_replaceFirst _ _
  covers x y := by
    rw [exhaustion.covers]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨p,hp⟩ := (tails_iff k x y).mp hk
      obtain ⟨i,hi⟩ := words.choose_spec ⟨k,p⟩
      refine ⟨i+1,?_⟩
      change replaceFirst (words.choose i).1 (words.choose i).2 x = y
      rw [hi]
      exact hp
    · rintro ⟨i,rfl⟩
      cases i with
      | zero => exact ⟨0, (tails 0).refl x⟩
      | succ i => exact ⟨_,tails_replaceFirst _ _ _⟩

@[simp] theorem enumeration_zero (x : Space) : enumeration.T 0 x = x := rfl

/-- Each k-prefix occurs once in a tail class, so its size is 2^k. -/
theorem tails_card (k : ℕ) (x : Space) :
    (exhaustion.finite k x).toFinset.card = 2^k := by
  classical
  let f (p : Fin k → Bool) := replaceFirst k p x
  have hi : Function.Injective f := by
    intro p q he
    funext i
    have h := congrArg (fun y : Space => y.val i) he
    simpa [f,replaceFirst,i.isLt] using h
  have eq : (exhaustion.finite k x).toFinset = Finset.univ.image f := by
    ext y
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    change (tails k).r x y ↔ _
    simp [tails_iff, f]
  rw [eq,Finset.card_image_of_injective _ hi, Finset.card_univ]
  simp

/-- The easy witness uses the uniform laws of the finite classes. -/
def easyRows : Rows E := exhaustion.uniformRows enumeration

theorem easyRows_atom (k : ℕ) (x y : Space) (h : (tails k).r x y) :
    easyRows.p k x {y} = ((2 : ℝ≥0∞)^k)⁻¹ := by
  rw [easyRows,exhaustion.uniform_atom enumeration k x y h,tails_card]
  norm_cast

theorem easyRows_eventually_eq {x y : Space} (h : E.r x y) :
    ∀ᶠ k in atTop, easyRows.p k x = easyRows.p k y :=
  exhaustion.uniformRows_eventually_eq enumeration h

theorem easyRows_witness : Witness easyRows :=
  exhaustion.uniformRows_witness enumeration

/-- The choice j = k is deterministic and tight on classes, for every loss. -/
theorem easyRows_success (L : Loss) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Succeeds easyRows
      (deterministic (E := E) μ (fun k _ => k) (fun _ => measurable_const)
        (fun _ _ _ _ => rfl)) L :=
  exhaustion.uniformRows_success enumeration L μ

end InvariantSampling.Binary
end
