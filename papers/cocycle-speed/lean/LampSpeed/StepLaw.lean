import LampSpeed.Moment
import LampSpeed.WalkHarmonic

/-! §3. Joint ergodicity of the steps and identification of the partial sums
with heights of the actual cocycle along left products. -/

open MeasureTheory Filter Finset
open LampSpeed.Strip LampSpeed.Wreath LampSpeed.Walk
noncomputable section
namespace LampSpeed.Transport

variable {M N X I : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X}
    (t : Transport (Wreath M) N μ) {k r : ℕ}

def move (g : I → Wreath M) (i : I) (x : X) := g i • x

include t in
theorem joint (e : Fin k → M) (Z : I → M) (A : ℕ) (z : Fin r → M)
    (hz : Submodule.span R (Set.range z) = ⊤) (hZ : Full Z z) :
    JointErgodic μ (move (X := X) (stepMap e Z A)) := by
  intro s hs h
  let P := fun g : Wreath M => (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s
  have prod (a b : Wreath M) (ha : P a) (hb : P b) : P (a*b) := by
    have h' := (t.pmp b).quasiMeasurePreserving.preimage_ae_eq ha
    simpa only [P, Set.preimage_preimage, mul_smul] using h'.trans hb
  have flip (a : Wreath M) (ha : P a) : P a⁻¹ := by
    have h' := (t.pmp a⁻¹).quasiMeasurePreserving.preimage_ae_eq ha
    simpa [P, Set.preimage_preimage] using h'.symm
  let v : Vec k A := fun _ => ⟨A, by omega⟩
  have hv : Wreath.code e v = 0 := by simp [Wreath.code, v, value]
  have main (i : I) : P (tau * put (Z i)) := by
    have h₁ : P (stepMap e Z A (i,v)) := h (i,v)
    simpa only [stepMap, Function.comp_apply, write, hv, add_zero, step] using h₁
  obtain ⟨i,hi⟩ := hZ.1
  have ht : P tau := by simpa [hi] using main i
  apply t.erg s hs
  refine generate z hz P ?_ prod flip ht ?_
  · simp [P]
  · intro j
    obtain ⟨l,hl⟩ := hZ.2 j
    simpa [hl] using prod _ _ (flip _ ht) (main l)

variable (g : I → Wreath M) (p : X × (ℕ → I))

omit [MeasurableSpace X] in
lemma iterate_move (n : ℕ) :
    (skew (move g))^[n] p = (path g p.2 n • p.1, fun j => p.2 (n+j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [skew, move, path_succ, mul_smul, Nat.add_assoc, Nat.add_comm 1]

def output (n : ℕ) := t.C (path g p.2 n) p.1

lemma output_zero : t.output g p 0 = 1 := t.identity _

lemma output_step (i : ℕ) :
    t.output g p (i+1) = t.C (g (p.2 i)) (path g p.2 i • p.1) * t.output g p i :=
  t.law _ _ _

lemma sum_height (j : ℕ) :
    (∑ i ∈ range j, obs (fun a => t.height (g a)) ((skew (move g))^[i] p)) =
      ((t.output g p j).ht : ℝ) := by
  induction j with
  | zero => simp [output_zero]
  | succ j ih =>
    rw [sum_range_succ, ih, output_step, mul_ht, Int.cast_add, iterate_move, add_comm]
    simp only [obs, Nat.add_zero, height]

lemma step_length (w : NormData N) (i : ℕ) :
    obs (fun a => t.cost w (g a)) ((skew (move g))^[i] p) =
      (w.len (t.output g p (i+1) * (t.output g p i)⁻¹) : ℝ) := by
  simp only [iterate_move, obs, Nat.add_zero, cost, output_step, mul_inv_cancel_right]

end LampSpeed.Transport
