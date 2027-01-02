import Weiss.Local.Exposure

/-! # Preserving the conditional probability bound through all colors -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local.Charts

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {T : Finset G} {n d : ℕ} (C : Charts T X n d)
    {Ω : Type} [Fintype Ω] {bad : X → (G → Ω) → Prop}

/-- Conditional probability to the power n is bounded by the chart product. -/
def Bound (bad : X → (G → Ω) → Prop) (k : ℕ) (f : X → Ω) (s : Scores X n) : Prop :=
  ∀ x, (chance bad C.c k f x)^n ≤ C.mass s x

theorem advance_bound (h : Tests T bad) {k : ℕ} (hk : k < d)
    {f : X → Ω} {s : Scores X n} (hs : C.Valid s) (hb : C.Bound bad k f s)
    {w : X → Ω} (hw : ∀ v, ∑ i, C.charge s (ratio bad C.c k f (w v)) v i ≤ (n : ℝ)) :
    C.Bound bad (k+1) (paint C.c k f w)
      (C.alter s k (fun v => ratio bad C.c k f (w v))) := by
  intro x
  by_cases ha : ∃ v ∈ sites T x, (C.c v).val = k
  · obtain ⟨v, hv, hvk⟩ := ha
    have hu (g : G) (hg : g ∈ T) (he : (C.c (g • x)).val = k) : g • x = v :=
      C.sep_sites (mem_sites.mpr ⟨g, hg, rfl⟩) hv (Fin.ext (he.trans hvk.symm))
    rw [chance_touch bad C.c k f T h.localize w x v hu, shot_eq bad C.c k f hk,
      mul_pow, C.mass_touch _ k _ hv hvk]
    have hr := ratio_nonneg bad C.c k f (w v)
    have hp := C.charge_pos s hs hr v
    have hpos := prod_pos (s := univ) (fun i _ => hp i)
    have hle := prod_bound hp (hw v)
    refine mul_le_mul (hb x) ?_ (pow_nonneg (hr x) _) (C.mass_range s hs x).1
    exact (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (pow_nonneg (hr x) _) hle)
  · push Not at ha
    have hn (g : G) (hg : g ∈ T) : (C.c (g • x)).val ≠ k :=
      ha _ (mem_sites.mpr ⟨g, hg, rfl⟩)
    rw [chance_untouched bad C.c k f T h.localize w x hn, C.mass_fixed _ k _ x ha]
    exact hb x

variable [MeasurableSpace Ω]

def Invariant (bad : X → (G → Ω) → Prop) (k : ℕ) : Prop :=
  ∃ (f : X → Ω) (s : Scores X n), Measurable f ∧ BorelScores s ∧
    C.Valid s ∧ C.Bound bad k f s

variable [Nonempty Ω]

theorem start {p : ℝ} (hp : 0 ≤ p) (htiny : 4 * ((T*T).card : ℝ) * p < 1)
    (hprob : ∀ x : X, (∑ σ : Fin d → Ω, FOne.ind (bad x (fun g => σ (C.c (g • x))))) ≤
        p^2 * (Fintype.card (Fin d → Ω) : ℝ)) : C.Invariant bad 0 := by
  let f : X → Ω := fun _ => Classical.arbitrary Ω
  have hvalid := C.valid_const hp htiny
  refine ⟨f, fun _ _ _ => p, measurable_const, fun _ => measurable_const, hvalid, ?_⟩
  intro x
  have hm := C.pos
  let i : Fin n := ⟨0, hm⟩
  have hp' : p ≤ 1 :=
    ((hvalid i (C.z x i)).lt_one (C.subset_tests x i (sites_self C.symm x))).le
  refine (pow_le_pow_left₀ (chance_nonneg ..) ?_ n).trans (C.mass_const hp hp' x)
  unfold chance
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (Fin d → Ω) : ℝ))).mpr
  simpa only [trial, Nat.not_lt_zero, if_false] using hprob x

theorem finish (h : C.Invariant bad d) :
    ∃ f : X → Ω, Measurable f ∧ ∀ x, ¬ bad x (fun g => f (g • x)) := by
  obtain ⟨f, s, hf, _, hs, hb⟩ := h
  refine ⟨f, hf, fun x hx => ?_⟩
  have he := (hb x).trans_lt (C.mass_range s hs x).2
  rw [chance_end, FOne.ind, if_pos hx, one_pow] at he
  exact (lt_irrefl _ he)

variable [MeasurableSingletonClass Ω] [StandardBorelSpace X]

theorem advance (h : Tests T bad) {k : ℕ} (hk : k < d) (hi : C.Invariant bad k) :
    C.Invariant bad (k+1) := by
  obtain ⟨f, s, hf, hs, hv, hb⟩ := hi
  let r := ratio bad C.c k f
  have hr (b : Ω) : Measurable (r b) := h.measurable_ratio C.coloring k hf b
  have hp (b : Ω) : MeasurableSet {v | ∑ i, C.charge s (r b) v i ≤ (n : ℝ)} := by
    have hmeas (i : Fin n) :=
      C.measurable_charge s hs (r := fun _ => r b) ((hr b).comp measurable_snd) i
    exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ => hmeas i) measurable_const
  have hex := C.exists_charge s (r := r) (sum_ratio bad C.c k f hk)
  have hwit := measurable_select (p := fun v b => ∑ i, C.charge s (r b) v i ≤ (n : ℝ)) hp hex
  obtain ⟨w, hw, hle⟩ := hwit
  have hr' : Measurable (fun p : Ω × X => r p.1 p.2) :=
    measurable_from_prod_countable_right hr
  let R (v : X) := r (w v)
  have hpair : Measurable (fun p : X × X => (w p.1, p.2)) :=
    (hw.comp measurable_fst).prodMk measurable_snd
  have hR := hr'.comp hpair
  have hnn (v x : X) : 0 ≤ R v x := ratio_nonneg bad C.c k f (w v) x
  have hstep := C.advance_bound h hk (w := w) hv hb hle
  exact ⟨_, _, measurable_paint C.coloring k hf hw,
    C.borel_alter s k R hs hR, C.valid_alter s k R hv hnn, hstep⟩

theorem run (h : Tests T bad) (hi : C.Invariant bad 0) :
    ∃ f : X → Ω, Measurable f ∧ ∀ x, ¬ bad x (fun g => f (g • x)) := by
  have hi' (k : ℕ) (hk : k ≤ d) : C.Invariant bad k := by
    induction k with
    | zero => exact hi
    | succ k ih => exact C.advance h hk (ih (Nat.le_of_succ_le hk))
  exact C.finish (hi' d le_rfl)

end Weiss.Local.Charts
