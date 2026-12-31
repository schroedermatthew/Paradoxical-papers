import InvariantSampling.Lower
import InvariantSampling.Smooth
import InvariantSampling.MenusUnbounded

/-! Sections 4–5. The nonsmooth obstruction uses one witness, chosen before
the loss and the law of the random weights. -/

open MeasureTheory Filter
noncomputable section
namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- The space of outcomes may be chosen separately for each witness. -/
def RandomSuccess (r : Rows E) (L : Loss) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω), StandardBorelSpace Ω ∧
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∃ W : Scheme E μ, Succeeds r W L

def Bounded (E : Setoid X) (u : ℕ → X → ℕ) : Prop :=
  ∃ H : ℕ → X → ℕ, (∀ n, Measurable (H n)) ∧ (∀ n x y, E.r x y → H n x = H n y) ∧
    ∀ x, ∀ᶠ n in atTop, u n x ≤ H n x

variable [StandardBorelSpace X] (a : Enumeration E)

include a in
private lemma reduce_delays {u : ℕ → X → ℕ} (hu : ∀ n, Measurable (u n))
    (hn : ¬ Bounded E u) : ∃ v : ℕ → X → ℕ, (∀ n, Measurable (v n)) ∧
      (∀ x, ¬ Moves E x → ∀ n, v n x = 0) ∧ ¬ Bounded E v := by
  classical
  let v (n : ℕ) (x : X) := if Moves E x then u n x else 0
  refine ⟨v, fun n => Measurable.ite a.measurable_moves (hu n) measurable_const,
    fun x hx n => by simp [v, hx], ?_⟩
  rintro ⟨H, hm, hi, hb⟩
  apply hn
  refine ⟨fun n x => if Moves E x then H n x else u n x,
    fun n => Measurable.ite a.measurable_moves (hm n) (hu n), ?_, ?_⟩
  · intro n x y hxy
    by_cases h : x = y
    · subst y; rfl
    have hx : Moves E x := ⟨y, hxy, Ne.symm h⟩
    simp [hx, (moves_iff hxy).mp hx, hi n x y hxy]
  · intro x
    filter_upwards [hb x] with n h
    by_cases hx : Moves E x
    · simpa [v, hx] using h
    · simp [hx]

include a

/-- Theorem C, nonsmooth direction from the input of [CS]. The construction
is independent of the choice of L, Ω, μ and W. -/
theorem obstructing_witness (ha : ∃ r : Rows E, Witness r)
    (hn : ∃ u : ℕ → X → ℕ, (∀ n, Measurable (u n)) ∧ ¬ Bounded E u) :
    ∃ p : Rows E, Witness p ∧ ∀ L : Loss, ¬ RandomSuccess p L := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨v, mv, hv⟩ := hn
  obtain ⟨u, hu, hz, hn⟩ := reduce_delays a mv hv
  obtain ⟨d⟩ := split_exists a
  let p := delayed a d r u hu
  refine ⟨p, delayed_witness a d r u hu hr, ?_⟩
  rintro L ⟨Ω, m, _, μ, hμ, W, hW⟩
  apply hn
  refine averaging_bound a.T a.meas a.covers u W L.Φ L.mono L.pos L.zero
    (defect p W) hW (fun x => ?_)
  by_cases hx : Moves E x
  · let y := d.pick (!d.side x) x
    have hxy : E.r x y := d.related _ _
    have hs : d.side y ≠ d.side x := by simp [y, d.hits _ _ hx]
    refine Or.inr ⟨y, hxy, fun n k ω => ?_⟩
    have hy : 0 ≤ delayMean u W k ω y :=
      tsum_nonneg fun j => mul_nonneg (W.nonneg _ _ _ _) (coeff_range u j y).1
    exact (initial_mass_le u W n k ω x).trans ((le_add_of_nonneg_right hy).trans
      (average_separation a d r u hu W k ω hxy hs))
  · exact Or.inl (hz x hx)

/-- The stronger quantifier order of the final sentence of Theorem C. -/
theorem theoremC_uniform (ge : Menus.GlimmEffros E) (ha : ∃ r : Rows E, Witness r)
    (ns : ¬Menus.Smooth E) : ∃ p : Rows E, Witness p ∧ ∀ L : Loss, ¬ RandomSuccess p L :=
  obstructing_witness a ha (Menus.no_bound E ge ns)

/-- Theorem C, using the same dichotomy input as Theorem B. -/
theorem theoremC (ge : Menus.GlimmEffros E) (ha : ∃ r : Rows E, Witness r)
    (L : Loss) :
    Menus.Smooth E ↔ ∀ r : Rows E, Witness r → RandomSuccess r L := by
  constructor
  · intro hs r hr
    exact ⟨Unit, inferInstance, inferInstance, Measure.dirac (), inferInstance,
      smooth_success a r L _ hr hs⟩
  · intro h
    by_contra ns
    obtain ⟨p, hp, bad⟩ := theoremC_uniform a ge ha ns
    exact bad L (h p hp)

end InvariantSampling
