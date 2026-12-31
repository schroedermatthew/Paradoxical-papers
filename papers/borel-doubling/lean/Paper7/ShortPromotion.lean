import Paper7.ShortGrade

/-! # Paper 7, §15.4. Promotion at a meeting without exchanging destinations

At score two, each input contributes at least one unit of u. The capacity
inequality then gives at most two units in the sum of 1 − l over outputs.
At score three, the inputs carry at least 2n − 1 units of flow. At score
four they supply at least 2n − 1 units of u, leaving no room for a positive
output unless it has positive net final count.
-/

noncomputable section
open Paper7.Threshold Set Classical
namespace Paper7.TreeGame.ShortData
variable {n : ℕ} {f : X n → X n} {short : Prop} (D : ShortData f short)

private theorem total {s : Star n} {a : Palette n → ℤ} {q : ℤ}
    (h : ∀ i ∈ s.inc, q ≤ a i) : (n : ℤ) * q ≤ ∑ i ∈ s.inc, a i := by
  simpa only [Finset.sum_const,Star.sizeIn,nsmul_eq_mul] using Finset.sum_le_sum h

theorem promote (hn : 2 ≤ n) (cases : short ∨ 3 ≤ n)
    (x : X n) (k : ℕ) (hk : 1 ≤ k) (top : k ≤ 5)
    (inp : ∀ i ∈ (star x).inc, k ≤ D.score i x) :
    ∃ i ∈ (star x).out, k+1 ≤ D.score i (turn i x) := by
  by_contra! bad
  have low (i) (hi : i ∈ (star x).out) : D.score i (turn i x) ≤ k :=
    Nat.le_of_lt_succ (bad i hi)
  have base := total (s := star x) (q := 1) (a := fun i => D.p i x)
    (fun i hi => by have := (D.pos x i).mp (hk.trans (inp i hi)); omega)
  have flow := D.flow_bound x
  have ends := D.incoming_last x
  by_cases small : k = 1
  · have h := Finset.sum_le_sum (s := (star x).out) (fun i hi =>
      (D.low hi).1 ((low i hi).trans small.le))
    have := D.outgoing_first x
    omega
  have second (i) (hi : i ∈ (star x).inc) : 2 ≤ D.score i x :=
    le_trans (by omega) (inp i hi)
  have big : 3 ≤ n := by
    rcases cases with hs|big
    · have h := total (s := star x) (fun i hi => D.high_short hs (second i hi))
      omega
    · exact big
  have fifth : k ≤ 4 := by
    by_contra! h
    have u := total (s := star x)
      (fun i hi => D.high.2.2.2 (le_trans h (inp i hi)))
    omega
  have mid := total (s := star x) (fun i hi => D.high.1 (second i hi))
  have cap := D.capacity x
  have slots : (∑ i ∈ (star x).out, (1 - D.lastNet i (turn i x))) ≤ 2 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Star.sizeOut,nsmul_eq_mul]
    omega
  by_cases two : k ≤ 2
  · have h := Finset.sum_le_sum (s := (star x).out) (fun i hi =>
      (D.low hi).2.1 ((low i hi).trans two))
    omega
  have heavy := total (s := star x) (fun i hi =>
    D.high.2.1 (le_trans (by omega) (inp i hi)))
  rw [Finset.sum_add_distrib] at heavy
  by_cases three : k ≤ 3
  · have h := Finset.sum_le_sum (s := (star x).out) (fun i hi =>
      (D.low hi).2.2.1 ((low i hi).trans three))
    rw [← Finset.mul_sum] at h
    omega
  have crowded := total (s := star x) (fun i hi =>
    D.high.2.2.1 (le_trans (by omega) (inp i hi)))
  rw [Finset.sum_add_distrib] at crowded
  have pos : ∃ i ∈ (star x).out, 0 < D.p i (turn i x) := by
    by_contra! no
    have h := Finset.sum_nonpos no
    omega
  obtain ⟨i,hi,yes⟩ := pos
  have paid := (D.low hi).2.2.2 ((low i hi).trans fifth) yes
  have h := Finset.single_le_sum (f := fun c => 1 - D.lastNet c (turn c x))
    (fun c hc => sub_nonneg.mpr
      ((sub_le_self _ (D.nonneg c _).2.2).trans (D.last_bound ((linked x c).mp hc)))) hi
  rw [Finset.sum_sub_distrib,Finset.sum_const,Star.sizeOut,nsmul_eq_mul] at h
  omega

end Paper7.TreeGame.ShortData
