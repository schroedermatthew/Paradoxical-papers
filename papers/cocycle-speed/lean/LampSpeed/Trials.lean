import LampSpeed.StepPath
import LampSpeed.WalkGood

/-! §4. Uniformly translating the first n digit vectors fixes both the
starting point and all background writes. More than half the translates
pass, and their source endpoints are pairwise distinct. -/

open MeasureTheory Filter Finset
open LampSpeed.Strip LampSpeed.Wreath LampSpeed.Walk
noncomputable section
namespace LampSpeed.Transport

variable {M N X I : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X}
    (t : Transport (Wreath M) N μ) (w : NormData N) {k r n A : ℕ}

def vary (a : Fin n → Vec k A) (i : ℕ) : Equiv.Perm (I × Vec k A) :=
  Equiv.prodCongr (Equiv.refl I) (Equiv.addLeft (if hi : i < n then a ⟨i,hi⟩ else 0))

omit [MeasurableSpace X] [MulAction (Wreath M) X] in
lemma many_paths {e : Fin k → M} (he : LinearIndependent R e) (Z : I → M)
    (p : X × (ℕ → I × Vec k A)) (n : ℕ) :
    Function.Injective (fun a : Fin n → Vec k A =>
      path (stepMap e Z A) (perturb (vary a) p).2 n) := by
  intro a b h
  have hab := recover he Z (perturb (vary a) p).2 (perturb (vary b) p).2 n (fun _ => rfl) h
  funext j
  have ht := hab j.val j.isLt
  simpa [perturb, vary, j.isLt] using ht

/-- Success is recorded directly for the path in the target. -/
def Pass (d ε : ℝ) (K n : ℕ) (u : ℕ → Wreath N) : Prop :=
  u 0 = 1 ∧ (∀ j ≤ n, |((u j).ht : ℝ) - j*d| ≤ ε*n) ∧
  (∀ i < n, (w.len (u (i+1) * (u i)⁻¹) : ℝ) ≤ ε*n) ∧
  (∑ i ∈ range n, (w.len (u (i+1) * (u i)⁻¹) : ℝ)) ≤ ((8*K*n : ℕ) : ℝ)

variable [IsProbabilityMeasure μ] [Fintype I] [Nonempty I]

private lemma avg_le {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) (a : ℝ)
    (h : ∀ i, f i ≤ a) : (Fintype.card J : ℝ)⁻¹ * ∑ i, f i ≤ a := by
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

theorem trials (hm : t.Moment w) {e : Fin k → M} (he : LinearIndependent R e)
    (Z : I → M) (z : Fin r → M) (hz : Submodule.span R (Set.range z) = ⊤) (hZ : Full Z z)
    (A K : ℕ) (hK : 0 < K) (hc : ∀ s, t.expense w (stepMap e Z A s) ≤ (K:ℝ))
    (ε : ℝ) (hε : 0 < ε) (F : Set X) (hF : MeasurableSet F) (hlarge : μ Fᶜ < 1/8) :
    ∀ᶠ n : ℕ in atTop, ∃ (x : X) (E : Finset (Fin n → Vec k A))
        (g : (Fin n → Vec k A) → Wreath M),
      (2*A+1)^(k*n) < 2*E.card ∧ Function.Injective g ∧
      ∀ a ∈ E, g a • x ∈ F ∧ ∃ u, Pass w (t.drift Z) ε K n u ∧ u n = t.C (g a) x := by
  let J := I × Vec k A
  let : MeasurableSpace J := ⊤
  let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  let g : J → Wreath M := stepMap e Z A
  let T : J → X → X := move g
  let Y := fun i => t.height (g i)
  let L := fun i => t.cost w (g i)
  have my : ∀ i, Measurable (Y i) := fun i => t.height_meas _
  have ml : ∀ i, Measurable (L i) := fun i => t.cost_meas _ _
  have hp : ∀ i, MeasurePreserving (T i) μ μ := fun i => t.pmp _
  obtain ⟨il,hl⟩ := obs_integral ml (fun i => hm _)
  have hl' : ∫ p, obs L p ∂Walk.law μ (uniform J) ≤ (K:ℝ) :=
    hl.trans_le (avg_le _ _ hc)
  have h3 := t.lemma3 w hm e Z A z hz hZ ε hε (1/8) (ENNReal.div_pos (by norm_num) (by finiteness))
  simp only [← t.sum_height, ← t.step_cost] at h3
  have hall := good μ (uniform J) T hp (obs Y) (obs L) il _ ε h3
    (fun _ => t.nonneg _ _ _) K hK hl' F hF hlarge
  filter_upwards [hall] with n hn
  have hs := measurable_good μ (uniform J) T hp (obs Y) (obs L)
    (meas_obs my) (meas_obs ml) (t.drift Z) ε K F hF n
  obtain ⟨p,E,hE,hgood⟩ := select_many μ (vary (I := I) (n := n) (k := k) (A := A)) _ hs hn
  refine ⟨p.1,E,fun a => path g (perturb (vary a) p).2 n, ?_, many_paths he Z p n, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin, Vec, Digit, pow_mul] using hE
  intro a ha
  let q := perturb (vary a) p
  obtain ⟨⟨hh,hi⟩,hb,hf⟩ := hgood a ha
  change ((skew (move g))^[n] q).1 ∈ F at hf
  rw [iterate_move] at hf
  refine ⟨hf, t.output g q, ⟨t.output_zero _ _, ?_, ?_, ?_⟩, rfl⟩
  · intro j hj
    rw [← t.sum_height]
    exact hh j hj
  · intro i h
    rw [← t.step_length]
    exact hi i h
  · simp_rw [← t.step_length]
    push_cast
    simpa only [Nat.cast_mul, mul_assoc] using hb

end LampSpeed.Transport
