import InvariantSampling.Criterion

/-! The two notions of smoothness in §1 and §3, and the loss domain of §4.
The dichotomy is stated in the selector form for countable relations. -/

open Filter MeasureTheory MeasurableSpace Set Topology
noncomputable section
namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def Classifiable (E : Setoid X) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
    ∃ f : X → Y, Measurable f ∧ ∀ x y, E.r x y ↔ f x = f y

open Menus in
private lemma escapes (z : Clock.Space) :
    ∃ m : Attempt Clock.one, ∀ n, ¬ (m n).val ⊆ (z n).val := by
  classical
  have h (n : ℕ) : ∃ a : Fin (width Clock.one n), a ∉ (z n).val := by
    have hlt : (z n).val.card < Fintype.card (Fin (width Clock.one n)) := by
      rw [(z n).property, Fintype.card_fin]
      unfold width
      exact (lt_mul_of_one_lt_right (by simp [quota, Clock.one])
        (one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.succ_ne_zero n)))
    by_contra! hall
    exact hlt.not_ge (by rw [← Finset.card_univ]; exact Finset.card_le_card fun i _ => hall i)
  choose a ha using h
  exact ⟨fun n => ⟨{a n}, by simp [Clock.one]⟩,
    fun n h => ha n (h (Finset.mem_singleton_self _))⟩

open Menus in
private lemma no_classifier {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (f : Clock.Space → Y) (mf : Measurable f)
    (hf : ∀ z w, SameTail z w ↔ f z = f w) : False := by
  let digit (i : ℕ) (z : Clock.Space) := mapNatBool Y (f z) i
  have m (i : ℕ) : Measurable (digit i) :=
    (measurable_pi_apply i).comp ((measurable_mapNatBool Y).comp mf)
  have inv (i : ℕ) (z w : Clock.Space) (h : SameTail z w) : digit i z = digit i w := by
    unfold digit
    rw [(hf _ _).mp h]
  choose bit hb using fun i => coordinate_constant (m i) (inv i)
  have H := residual_all hb
  obtain ⟨z, hz⟩ := H.exists
  obtain ⟨mnu, hbad⟩ := escapes z
  obtain ⟨w, hw, hcap⟩ := (H.and (capture_dense mnu).residual).exists
  have he : f z = f w := injective_mapNatBool Y (funext fun i => (hz i).trans (hw i).symm)
  obtain ⟨n, hn, hi⟩ := (((hf _ _).mpr he).and hcap).exists
  exact hbad n (hn.symm ▸ hi)

open Menus in
/-- K, Proposition 3.12 in the presence of the selector dichotomy. -/
theorem smooth_iff [StandardBorelSpace X] (ge : GlimmEffros E) :
    Classifiable E ↔ Smooth E := by
  constructor
  · rintro ⟨Y, m, std, f, mf, hf⟩
    by_contra ns
    obtain ⟨g, mg, _, hg⟩ := ge ns
    have hk : ∀ i, 0 < Clock.one i := fun _ => Nat.zero_lt_succ _
    exact no_classifier (f ∘ g ∘ encode hk) (mf.comp (mg.comp (encode_measurable hk)))
      fun x y => (encode_tail hk x y).symm.trans ((hg _ _).symm.trans (hf _ _))
  · rintro ⟨f, mf, hr, hi⟩
    refine ⟨X, inferInstance, inferInstance, f, mf, fun x y => ⟨hi x y, fun h => ?_⟩⟩
    exact E.trans (hr x) (h.symm ▸ E.symm (hr y))

/-- Theorem B in the classifying-map formulation of Section 1. -/
theorem theoremB [StandardBorelSpace X] (a : Enumeration E) (ge : Menus.GlimmEffros E)
    (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    List.TFAE [Classifiable E, Menus.Answers E, Menus.MenusWork E k] := by
  rw [propext (smooth_iff ge)]
  exact Menus.theoremB E a.T ⟨a.meas, a.covers⟩ ge k hk

/-- A loss supplied on exactly the interval of the paper. -/
structure IntervalLoss where
  f : Icc (0 : ℝ) 2 → ℝ
  mono : Monotone f
  zero : f ⟨0, by constructor <;> norm_num⟩ = 0
  cont : ContinuousAt f ⟨0, by constructor <;> norm_num⟩
  pos : ∀ t, 0 < t.val → 0 < f t

private def clamp (t : ℝ) : Icc (0 : ℝ) 2 :=
  ⟨max 0 (min t 2), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma IntervalLoss.on_interval (t : Icc (0 : ℝ) 2) : clamp t.val = t := by
  apply Subtype.ext
  exact (max_eq_right (le_min t.property.1 (by norm_num))).trans (min_eq_left t.property.2)

def IntervalLoss.extend (L : IntervalLoss) : Loss where
  Φ t := L.f (clamp t)
  mono _ _ h := L.mono (max_le_max le_rfl (min_le_min h le_rfl))
  zero := by
    have e : clamp 0 = ⟨0, by constructor <;> norm_num⟩ := by ext; norm_num [clamp]
    rw [e]; exact L.zero
  cont := by
    have hc : Continuous clamp := by unfold clamp; fun_prop
    have h : ContinuousAt L.f (clamp 0) := by
      have e : clamp 0 = ⟨0, by constructor <;> norm_num⟩ := by ext; norm_num [clamp]
      rw [e]; exact L.cont
    exact h.comp hc.continuousAt
  pos _ h := L.pos _ (lt_max_of_lt_right (lt_min h (by norm_num)))

lemma IntervalLoss.agree (L : IntervalLoss) (t : Icc (0 : ℝ) 2) :
    L.extend.Φ t.val = L.f t := congrArg L.f (on_interval t)

/-- Theorem C with a classifier target and a loss defined on [0,2]. -/
theorem theoremC_interval [StandardBorelSpace X] (a : Enumeration E) (ge : Menus.GlimmEffros E)
    (ha : ∃ r : Rows E, Witness r) (L : IntervalLoss) :
    Classifiable E ↔ ∀ r : Rows E, Witness r → RandomSuccess r L.extend :=
  (smooth_iff ge).trans (theoremC a ge ha L.extend)

/-- With a representative the maximum over an expanding finite prefix
eventually dominates the prescribed sequence at each point. -/
theorem bounded_of_selector (a : Enumeration E) (hs : Menus.Smooth E)
    (u : ℕ → X → ℕ) (hu : ∀ n, Measurable (u n)) : Bounded E u := by
  obtain ⟨f, mf, hf, inv⟩ := hs
  let H (n : ℕ) (x : X) := ⨆ i : Fin (n+1), u n (a.T i (f x))
  refine ⟨H, fun n => Measurable.iSup fun i => (hu n).comp ((a.meas i).comp mf),
    fun n x y h => ?_, fun x => ?_⟩
  · unfold H
    rw [inv x y h]
  · obtain ⟨i, hi⟩ := (a.covers _ _).mp (E.symm (hf x))
    filter_upwards [eventually_ge_atTop i] with n hn
    let g (j : Fin (n+1)) := u n (a.T j (f x))
    have h := le_ciSup (f := g) (finite_range g).bddAbove ⟨i, Nat.lt_succ_of_le hn⟩
    change u n (a.T i (f x)) ≤ H n x at h
    rwa [hi] at h

/-- Both implications of the boundedness criterion used in §5. -/
theorem bounded_criterion [StandardBorelSpace X] (a : Enumeration E) (ge : Menus.GlimmEffros E) :
    Classifiable E ↔ ∀ u : ℕ → X → ℕ, (∀ n, Measurable (u n)) → Bounded E u := by
  rw [smooth_iff ge]
  refine ⟨bounded_of_selector a, fun h => ?_⟩
  by_contra ns
  obtain ⟨u, hu, hbad⟩ := Menus.no_bound E ge ns
  exact hbad (h u hu)

end InvariantSampling
