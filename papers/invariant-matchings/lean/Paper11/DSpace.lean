import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.DiscreteSubset
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper 11: cycles that converge to two lines (Section 5)

The space `D` consists of the points `cyc n j` of cycles, the points of two lines and a point at infinity. The cycle with the index `n` has the length
`2 (n + 2)`, so `n + 2` is the index of the text. The map `T` advances the position by one.

Every point has a kind: `0` on `A₀`, `1` on `A₁` and `2` on `A₂`. The code of a point is the list of the kinds of its iterates, indexed by the
integers. We give `D` the topology in which the code is continuous. The file `DBases` shows that this is the topology of the text, by computing the
neighborhood bases.
-/

namespace Paper11

open Set Function Filter Topology

/-- The points of the space `D`. -/
inductive D
  | cyc (n : ℕ) (j : ZMod (2 * (n + 2)))
  | line (e : Bool) (k : ℤ)
  | inf

namespace D

/-- The position advances by `k`. -/
def adv (k : ℤ) : D → D
  | cyc n j => cyc n (j + k)
  | line e i => line e (i + k)
  | inf => inf

/-- The kind of a point: `0` on `A₀`, `1` on `A₁`, `2` on `A₂`. -/
def kind : D → Fin 3
  | cyc n j => if j = 0 then 0 else if j = ((n + 2 : ℕ) : ZMod (2 * (n + 2))) then 1 else 2
  | line e i => if i = 0 then (if e then 1 else 0) else 2
  | inf => 2

/-- The kinds of all iterates. -/
def code (u : D) (k : ℤ) : Fin 3 := kind (adv k u)

theorem adv_zero (u : D) : adv 0 u = u := by cases u <;> simp [adv]
theorem adv_adv (k l : ℤ) (u : D) : adv k (adv l u) = adv (l + k) u := by cases u <;> simp [adv, add_assoc]

theorem code_adv (k l : ℤ) (u : D) : code (adv l u) k = code u (l + k) := by rw [code, code, adv_adv]

section Modular

variable {n : ℕ} {k : ℤ}

theorem intCast_eq_zero_iff (n : ℕ) (k : ℤ) : ((k : ℤ) : ZMod (2 * (n + 2))) = 0 ↔ ((2 * (n + 2) : ℕ) : ℤ) ∣ k := ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- A small number is zero modulo the length only if it is zero. -/
theorem intCast_eq_zero_of_lt (h : |k| < n + 2) : ((k : ℤ) : ZMod (2 * (n + 2))) = 0 ↔ k = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1]; simp⟩
  obtain ⟨c, hc⟩ := (intCast_eq_zero_iff n k).1 h1
  rw [abs_lt] at h
  push_cast at hc
  have h2 : c = 0 := by
    by_contra h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · nlinarith
    · nlinarith
  rw [hc, h2, mul_zero]

/-- A small number is not half of the length modulo the length. -/
theorem intCast_ne_half (h : |k| < n + 2) : ((k : ℤ) : ZMod (2 * (n + 2))) ≠ ((n + 2 : ℕ) : ZMod (2 * (n + 2))) := fun h1 => by
  have h2 : ((k - (n + 2 : ℕ) : ℤ) : ZMod (2 * (n + 2))) = 0 := by push_cast; push_cast at h1; rw [h1]; ring
  obtain ⟨c, hc⟩ := (intCast_eq_zero_iff n _).1 h2
  rw [abs_lt] at h
  push_cast at hc
  rcases le_or_gt 0 c with h3 | h3
  · nlinarith
  · nlinarith

theorem half_add_half (n : ℕ) : ((n + 2 : ℕ) : ZMod (2 * (n + 2))) + ((n + 2 : ℕ) : ZMod (2 * (n + 2))) = 0 := by
  rw [← Nat.cast_add, ← two_mul]; exact ZMod.natCast_self _

theorem half_ne_zero (n : ℕ) : ((n + 2 : ℕ) : ZMod (2 * (n + 2))) ≠ 0 := fun h => by
  have h1 := (ZMod.natCast_eq_zero_iff _ _).1 h
  have h2 := Nat.le_of_dvd (by omega) h1
  omega

end Modular

/-! ### Convergence of codes -/

theorem code_cyc (n : ℕ) (j : ZMod (2 * (n + 2))) (k : ℤ) : code (cyc n j) k =
    if j + k = 0 then 0 else if j + k = ((n + 2 : ℕ) : ZMod (2 * (n + 2))) then 1 else 2 := rfl

theorem code_line (e : Bool) (i k : ℤ) : code (line e i) k = if i + k = 0 then (if e then 1 else 0) else 2 := rfl

theorem code_inf (k : ℤ) : code inf k = 2 := rfl

/-- The points with fixed position of the long cycles look like points of the first line. -/
theorem code_first {n : ℕ} {i k : ℤ} (h : |i + k| < n + 2) : code (cyc n (i : ZMod (2 * (n + 2)))) k = code (line false i) k := by
  rw [code_cyc, code_line, ← Int.cast_add]
  by_cases h1 : i + k = 0
  · rw [ite_eq_left h1, ite_eq_left ((intCast_eq_zero_of_lt h).2 h1)]; rfl
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((intCast_eq_zero_of_lt h).1 h2), ite_eq_right (intCast_ne_half h)]

/-- The points near the opposite position of the long cycles look like points of the second line. -/
theorem code_second {n : ℕ} {i k : ℤ} (h : |i + k| < n + 2) :
    code (cyc n (((n + 2 : ℕ) : ZMod (2 * (n + 2))) + (i : ZMod (2 * (n + 2))))) k = code (line true i) k := by
  rw [code_cyc, code_line, add_assoc, ← Int.cast_add]
  have h3 : ((n + 2 : ℕ) : ZMod (2 * (n + 2))) + ((i + k : ℤ) : ZMod (2 * (n + 2))) = 0 ↔
      ((i + k : ℤ) : ZMod (2 * (n + 2))) = ((n + 2 : ℕ) : ZMod (2 * (n + 2))) := by
    rw [← half_add_half n]; exact ⟨fun h => add_left_cancel h, fun h => by rw [h]⟩
  rw [ite_eq_right fun h2 => intCast_ne_half h (h3.1 h2)]
  by_cases h1 : i + k = 0
  · rw [ite_eq_left h1, ite_eq_left (by rw [(intCast_eq_zero_of_lt h).2 h1, add_zero])]; rfl
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((intCast_eq_zero_of_lt h).1 (by simpa using h2))]

/-- The positions of the marks of the kind zero on a cycle. -/
theorem code_cyc_eq_zero (n : ℕ) (j : ZMod (2 * (n + 2))) (k : ℤ) : code (cyc n j) k = 0 ↔ j + k = 0 := by
  rw [code_cyc]
  by_cases h : j + k = 0
  · simp [h]
  · rw [ite_eq_right h]
    by_cases h' : j + k = ((n + 2 : ℕ) : ZMod (2 * (n + 2)))
    · rw [ite_eq_left h']; simp [h]
    · rw [ite_eq_right h']; simp [h]

theorem exists_add_eq_zero (n : ℕ) (j : ZMod (2 * (n + 2))) : ∃ k : ℤ, j + k = 0 := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (-j)
  exact ⟨k, by rw [hk, add_neg_cancel]⟩

/-- These marks are periodic with the length of the cycle. -/
theorem add_eq_zero_iff_dvd {n : ℕ} {j : ZMod (2 * (n + 2))} {k : ℤ} (hk : j + k = 0) (l : ℤ) :
    j + (k + l : ℤ) = 0 ↔ ((2 * (n + 2) : ℕ) : ℤ) ∣ l := by
  rw [Int.cast_add, ← add_assoc, hk, zero_add, intCast_eq_zero_iff]

/-- The code determines the point. -/
theorem code_injective : Injective code := by
  have hzero := code_cyc_eq_zero
  have hex := exists_add_eq_zero
  have hper : ∀ (n : ℕ) (j : ZMod (2 * (n + 2))) (k : ℤ), j + k = 0 → ∀ l : ℤ, j + (k + l : ℤ) = 0 ↔ ((2 * (n + 2) : ℕ) : ℤ) ∣ l :=
    fun n j k hk l => add_eq_zero_iff_dvd hk l
  have hdvd : ∀ (n n' : ℕ) (j : ZMod (2 * (n + 2))) (j' : ZMod (2 * (n' + 2))), code (cyc n j) = code (cyc n' j') → n = n' := fun n n' j j' h => by
    obtain ⟨k, hk⟩ := hex n j
    have hk' : j' + k = 0 := (hzero n' j' k).1 (by rw [← h]; exact (hzero n j k).2 hk)
    have h1 : ∀ l : ℤ, ((2 * (n + 2) : ℕ) : ℤ) ∣ l ↔ ((2 * (n' + 2) : ℕ) : ℤ) ∣ l := fun l => by
      rw [← hper n j k hk, ← hper n' j' k hk', ← hzero, ← hzero, h]
    have h2 := Int.natCast_dvd_natCast.1 ((h1 _).1 (dvd_refl _))
    have h3 := Int.natCast_dvd_natCast.1 ((h1 _).2 (dvd_refl _))
    have h4 := Nat.dvd_antisymm h2 h3
    omega
  have hcl : ∀ (n : ℕ) (j : ZMod (2 * (n + 2))) (e : Bool) (i : ℤ), code (cyc n j) ≠ code (line e i) := fun n j e i h => by
    -- a cycle has two marks of the kind zero, a line at most one
    obtain ⟨k, hk⟩ := hex n j
    have h1 : ∀ k : ℤ, j + k = 0 → i + k = 0 := fun k hk => by
      have h2 := (hzero n j k).2 hk
      rw [h, code_line] at h2
      by_contra h3
      rw [ite_eq_right h3] at h2
      exact absurd h2 (by decide)
    have h2 := h1 _ ((hper n j k hk ((2 * (n + 2) : ℕ) : ℤ)).2 (dvd_refl _))
    have h3 := h1 k hk
    push_cast at h2
    omega
  have hci : ∀ (n : ℕ) (j : ZMod (2 * (n + 2))), code (cyc n j) ≠ code inf := fun n j h => by
    obtain ⟨k, hk⟩ := hex n j
    have h2 := (hzero n j k).2 hk
    rw [h, code_inf] at h2
    exact absurd h2 (by decide)
  have hli : ∀ (e : Bool) (i : ℤ), code (line e i) ≠ code inf := fun e i h => by
    have h1 := congrFun h (-i)
    rw [code_line, code_inf, ite_eq_left (add_neg_cancel i)] at h1
    cases e <;> simp at h1
  intro u v h
  rcases u with ⟨n, j⟩ | ⟨e, i⟩ | _ <;> rcases v with ⟨n', j'⟩ | ⟨e', i'⟩ | _
  · obtain rfl := hdvd n n' j j' h
    obtain ⟨k, hk⟩ := hex n j
    have hk' : j' + k = 0 := (hzero n j' k).1 (by rw [← h]; exact (hzero n j k).2 hk)
    rw [add_right_cancel (hk.trans hk'.symm)]
  · exact absurd h (hcl n j e' i')
  · exact absurd h (hci n j)
  · exact absurd h.symm (hcl n' j' e i)
  · have h1 := congrFun h (-i)
    rw [code_line, code_line, ite_eq_left (add_neg_cancel i)] at h1
    by_cases h2 : i' + -i = 0
    · rw [ite_eq_left h2] at h1
      have h3 : i' = i := by omega
      have h4 : e = e' := by cases e <;> cases e' <;> simp at h1 ⊢
      rw [h3, h4]
    · rw [ite_eq_right h2] at h1
      cases e <;> simp at h1
  · exact absurd h (hli e i)
  · exact absurd h.symm (hci n' j')
  · exact absurd h.symm (hli e' i')
  · rfl

/-! ### The topology -/

/-- The coarsest topology in which the kinds of all iterates are locally constant. -/
instance : TopologicalSpace D := TopologicalSpace.induced code inferInstance

theorem isEmbedding_code : IsEmbedding code := ⟨⟨rfl⟩, code_injective⟩

theorem continuous_code (k : ℤ) : Continuous fun u : D => code u k := (continuous_apply k).comp isEmbedding_code.continuous

theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → D} {u : D} : Tendsto f l (𝓝 u) ↔ ∀ k, ∀ᶠ i in l, code (f i) k = code u k := by
  rw [isEmbedding_code.tendsto_nhds_iff, tendsto_pi_nhds]
  exact forall_congr' fun k => by rw [nhds_discrete, tendsto_pure]; rfl

instance : T2Space D := isEmbedding_code.t2Space
instance : SecondCountableTopology D := isEmbedding_code.secondCountableTopology
instance : TotallyDisconnectedSpace D := isEmbedding_code.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The map `T` of the text and its iterates are homeomorphisms. -/
def shift (k : ℤ) : D ≃ₜ D where
  toFun := adv k
  invFun := adv (-k)
  left_inv u := by rw [adv_adv, add_neg_cancel, adv_zero]
  right_inv u := by rw [adv_adv, neg_add_cancel, adv_zero]
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun l => by
    have h : (fun u => (code ∘ adv k) u l) = fun u => code u (k + l) := funext fun u => code_adv l k u
    rw [h]; exact continuous_code _)
  continuous_invFun := continuous_induced_rng.2 (continuous_pi fun l => by
    have h : (fun u => (code ∘ adv (-k)) u l) = fun u => code u (-k + l) := funext fun u => code_adv l (-k) u
    rw [h]; exact continuous_code _)

@[simp] theorem shift_apply (k : ℤ) (u : D) : shift k u = adv k u := rfl

/-- The sets `A₀`, `A₁`, `A₂` of the text. -/
def A (e : Fin 3) : Set D := {u | kind u = e}

theorem isClopen_A (e : Fin 3) : IsClopen (A e) := by
  have h : A e = (fun u => code u 0) ⁻¹' {e} := ext fun u => by rw [mem_preimage, code, adv_zero]; rfl
  rw [h]
  exact (isClopen_discrete {e}).preimage (continuous_code 0)

theorem tendsto_first (i : ℤ) : Tendsto (fun n : ℕ => cyc n (i : ZMod (2 * (n + 2)))) atTop (𝓝 (line false i)) :=
  tendsto_iff.2 fun k => by
    filter_upwards [eventually_ge_atTop (|i + k|).toNat] with n hn
    refine code_first ?_
    have := Int.self_le_toNat |i + k|
    omega

theorem tendsto_second (i : ℤ) : Tendsto (fun n : ℕ => cyc n (((n + 2 : ℕ) : ZMod (2 * (n + 2))) + (i : ZMod (2 * (n + 2))))) atTop
    (𝓝 (line true i)) := tendsto_iff.2 fun k => by
  filter_upwards [eventually_ge_atTop (|i + k|).toNat] with n hn
  refine code_second ?_
  have := Int.self_le_toNat |i + k|
  omega

theorem tendsto_line (e : Bool) : Tendsto (line e) cofinite (𝓝 inf) := tendsto_iff.2 fun k => by
  refine (Set.finite_singleton (-k)).subset fun i hi => ?_
  by_contra h
  refine hi ?_
  have h1 : i + k ≠ 0 := fun h2 => h (eq_neg_of_add_eq_zero_left h2)
  change code (line e i) k = code inf k
  rw [code_line, ite_eq_right h1, code_inf]

theorem mem_A_zero {u : D} : u ∈ A 0 ↔ u = line false 0 ∨ ∃ n, u = cyc n 0 := by
  rcases u with ⟨n, j⟩ | ⟨e, i⟩ | _
  · change (if j = 0 then (0 : Fin 3) else if j = ((n + 2 : ℕ) : ZMod (2 * (n + 2))) then 1 else 2) = 0 ↔ _
    by_cases h : j = 0
    · subst h; simp
    · rw [ite_eq_right h]
      constructor
      · intro h1
        split_ifs at h1
        all_goals exact absurd h1 (by decide)
      · rintro (h1 | ⟨m, h1⟩)
        · exact D.noConfusion h1
        · obtain ⟨rfl, h2⟩ := D.cyc.inj h1
          exact absurd (eq_of_heq h2) h
  · change (if i = 0 then (if e then (1 : Fin 3) else 0) else 2) = 0 ↔ _
    by_cases h : i = 0
    · subst h; cases e <;> simp
    · rw [ite_eq_right h]; simp [h]
  · change (2 : Fin 3) = 0 ↔ _
    simp

theorem mem_A_one {u : D} : u ∈ A 1 ↔ u = line true 0 ∨ ∃ n : ℕ, u = cyc n ((n + 2 : ℕ) : ZMod (2 * (n + 2))) := by
  rcases u with ⟨n, j⟩ | ⟨e, i⟩ | _
  · change (if j = 0 then (0 : Fin 3) else if j = ((n + 2 : ℕ) : ZMod (2 * (n + 2))) then 1 else 2) = 1 ↔ _
    by_cases h : j = ((n + 2 : ℕ) : ZMod (2 * (n + 2)))
    · subst h
      rw [ite_eq_right (half_ne_zero n), ite_eq_left rfl]
      exact ⟨fun _ => Or.inr ⟨n, rfl⟩, fun _ => rfl⟩
    · rw [ite_eq_right h]
      constructor
      · intro h1
        split_ifs at h1
        all_goals exact absurd h1 (by decide)
      · rintro (h1 | ⟨m, h1⟩)
        · exact D.noConfusion h1
        · obtain ⟨rfl, h2⟩ := D.cyc.inj h1
          exact absurd (eq_of_heq h2) h
  · change (if i = 0 then (if e then (1 : Fin 3) else 0) else 2) = 1 ↔ _
    by_cases h : i = 0
    · subst h; cases e <;> simp
    · rw [ite_eq_right h]; simp [h]
  · change (2 : Fin 3) = 1 ↔ _
    simp

theorem isCompact_A_zero : IsCompact (A 0) := by
  have h := (tendsto_first 0).isCompact_insert_range
  convert h using 1
  ext u
  rw [mem_A_zero, mem_insert_iff]
  simp [eq_comm]

theorem isCompact_A_one : IsCompact (A 1) := by
  have h := (tendsto_second 0).isCompact_insert_range
  convert h using 1
  ext u
  rw [mem_A_one, mem_insert_iff]
  simp [eq_comm]

/-- **Lemma 6, part 1.** The space is compact. -/
instance : CompactSpace D := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ?_⟩
  by_cases h : ∃ k : ℤ, ∃ e : Fin 3, e ≠ 2 ∧ (shift k ⁻¹' A e) ∈ f
  · obtain ⟨k, e, he, hf⟩ := h
    have h1 : IsCompact (shift k ⁻¹' A e) := by
      rw [(shift k).isCompact_preimage]
      fin_cases e
      · exact isCompact_A_zero
      · exact isCompact_A_one
      · exact absurd rfl he
    obtain ⟨u, -, hu⟩ := isCompact_iff_ultrafilter_le_nhds.1 h1 f (le_principal_iff.2 hf)
    exact ⟨u, mem_univ u, hu⟩
  · push Not at h
    refine ⟨inf, mem_univ _, ?_⟩
    have h1 : Tendsto id (f : Filter D) (𝓝 inf) := tendsto_iff.2 fun k => by
      have h2 : ∀ e : Fin 3, e ≠ 2 → (shift k ⁻¹' A e)ᶜ ∈ f := fun e he => Ultrafilter.compl_mem_iff_notMem.2 (h k e he)
      filter_upwards [h2 0 (by decide), h2 1 (by decide)] with u hu hu'
      have h3 : kind (adv k u) ≠ 0 := hu
      have h4 : kind (adv k u) ≠ 1 := hu'
      change kind (adv k u) = 2
      generalize kind (adv k u) = x at h3 h4 ⊢
      fin_cases x <;> simp_all
    exact h1

/-- The points of the cycles are isolated. -/
theorem isOpen_cyc (n : ℕ) (j : ZMod (2 * (n + 2))) : IsOpen ({cyc n j} : Set D) := by
  obtain ⟨k, hk⟩ := exists_add_eq_zero n j
  -- the first two marks of the kind zero from the position `k` on have the distance `2 (n + 2)`
  have h1 : ({cyc n j} : Set D) = {u | code u k = 0} ∩ {u | code u (k + (2 * (n + 2) : ℕ)) = 0} ∩
      ⋂ l ∈ Ioo (0 : ℤ) (2 * (n + 2) : ℕ), {u | code u (k + l) = 0}ᶜ := by
    ext u
    simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      refine ⟨⟨(code_cyc_eq_zero n j k).2 hk, (code_cyc_eq_zero n j _).2 ((add_eq_zero_iff_dvd hk _).2 (dvd_refl _))⟩, fun l hl h => ?_⟩
      have h2 := Int.le_of_dvd hl.1 ((add_eq_zero_iff_dvd hk _).1 ((code_cyc_eq_zero n j _).1 h))
      exact absurd hl.2 (not_lt.2 h2)
    · rintro ⟨⟨h2, h3⟩, h4⟩
      rcases u with ⟨n', j'⟩ | ⟨e, i⟩ | _
      · have h5 := (code_cyc_eq_zero n' j' k).1 h2
        have h6 := (add_eq_zero_iff_dvd h5 _).1 ((code_cyc_eq_zero n' j' _).1 h3)
        have h7 : ¬(2 * (n' + 2) < 2 * (n + 2)) := fun h7 => h4 ((2 * (n' + 2) : ℕ) : ℤ) ⟨by positivity, by exact_mod_cast h7⟩
          ((code_cyc_eq_zero n' j' _).2 ((add_eq_zero_iff_dvd h5 _).2 (dvd_refl _)))
        have h8 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h6)
        obtain rfl : n' = n := by omega
        rw [add_right_cancel (h5.trans hk.symm)]
      · have h5 : ∀ l, code (line e i) l = 0 → i + l = 0 := fun l hl => by
          rw [code_line] at hl
          by_contra h
          rw [ite_eq_right h] at hl
          exact absurd hl (by decide)
        have h6 := h5 _ h2
        have h7 := h5 _ h3
        push_cast at h7
        omega
      · rw [code_inf] at h2; exact absurd h2 (by decide)
  have h2 : ∀ l : ℤ, IsClopen {u : D | code u l = 0} := fun l => (isClopen_discrete {0}).preimage (continuous_code l)
  rw [h1]
  exact ((h2 _).2.inter (h2 _).2).inter ((Set.finite_Ioo _ _).isOpen_biInter fun l _ => (h2 _).compl.2)

/-- The points of the cycles are dense. -/
theorem exists_cyc_mem {U : Set D} (hU : IsOpen U) (hne : U.Nonempty) : ∃ n j, cyc n j ∈ U := by
  have h1 : ∀ e i, line e i ∈ U → ∃ n j, cyc n j ∈ U := fun e i h => by
    cases e
    · obtain ⟨n, hn⟩ := ((tendsto_first i).eventually (hU.mem_nhds h)).exists
      exact ⟨n, _, hn⟩
    · obtain ⟨n, hn⟩ := ((tendsto_second i).eventually (hU.mem_nhds h)).exists
      exact ⟨n, _, hn⟩
  obtain ⟨u, hu⟩ := hne
  rcases u with ⟨n, j⟩ | ⟨e, i⟩ | _
  · exact ⟨n, j, hu⟩
  · exact h1 e i hu
  · obtain ⟨i, hi⟩ := ((tendsto_line false).eventually (hU.mem_nhds hu)).exists
    exact h1 false i hi

/-- **Lemma 6, part 1.** The map `T` takes `A₀` and `A₁` into `A₂`. -/
theorem shift_A_zero : MapsTo (shift 1) (A 0) (A 2) := fun u hu => by
  rcases mem_A_zero.1 hu with rfl | ⟨n, rfl⟩
  · change code (line false 0) 1 = 2
    decide
  · change code (cyc n 0) 1 = 2
    have h1 : |(1 : ℤ)| < n + 2 := by rw [abs_one]; omega
    rw [code_cyc, zero_add, ite_eq_right fun h => absurd ((intCast_eq_zero_of_lt h1).1 h) one_ne_zero, ite_eq_right (intCast_ne_half h1)]

theorem shift_A_one : MapsTo (shift 1) (A 1) (A 2) := fun u hu => by
  rcases mem_A_one.1 hu with rfl | ⟨n, rfl⟩
  · change code (line true 0) 1 = 2
    decide
  · have h1 : |(0 : ℤ) + 1| < n + 2 := by rw [zero_add, abs_one]; omega
    have h2 := code_second h1
    rw [Int.cast_zero, add_zero] at h2
    change code (cyc n ((n + 2 : ℕ) : ZMod (2 * (n + 2)))) 1 = 2
    rw [h2]; decide

end D

end Paper11
