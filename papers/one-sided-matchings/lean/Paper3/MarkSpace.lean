import Paper3.MarkTopology

/-!
# Paper 3, §3.1: The shift homeomorphism `L`, Borel phase `φ`, and nonexistence of continuous phase

Constructs the shift homeomorphism `KMark.shift : KMark d ≃ₜ KMark d` (`L`), the Borel phase map
`KMark.phase : KMark d → ZMod d` incrementing by `1` at every step (`isBorelMap_phase`),
existence of a unique zero-phase mark in every `d`-block (`existsUnique_phase_zero`), and proves
no continuous map increments modulo `d` (`no_continuous_phase`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace KMark

variable {d : ℕ} [NeZero d]

/-! ### The shift homeomorphism `L` (§3.1) -/

/-- Forward shift `L`: `x_n ↦ x_{n+1}`, `p_j ↦ p_{j+1}` (§3.1). -/
def shiftFun : KMark d → KMark d
  | pt n => pt (n + 1)
  | lim j => lim (j + 1)

/-- Inverse shift `L⁻¹`: `x_n ↦ x_{n-1}`, `p_j ↦ p_{j-1}`. -/
def unshiftFun : KMark d → KMark d
  | pt n => pt (n - 1)
  | lim j => lim (j - 1)

theorem continuous_shiftFun : Continuous (shiftFun (d := d)) := by
  rw [continuous_def]
  intro U hU j hj
  obtain ⟨b, hb⟩ := hU (j + 1) hj
  refine ⟨b + 2, fun v hv => hb ?_⟩
  rcases hv with rfl | ⟨n, rfl, hl, hgt⟩
  · exact Or.inl rfl
  · have hne : n ≠ -1 := by
      intro h; subst h; simp at hgt; omega
    have hgt' : (b : ℤ) < |n + 1| := by
      rcases le_or_gt 0 n with h0 | h0
      · rw [abs_of_nonneg h0] at hgt; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg h0] at hgt; rw [abs_of_neg (by omega)]; omega
    refine Or.inr ⟨n + 1, rfl, ?_, hgt'⟩
    rw [tailLabel_succ d hne, hl]

theorem continuous_unshiftFun : Continuous (unshiftFun (d := d)) := by
  rw [continuous_def]
  intro U hU j hj
  obtain ⟨b, hb⟩ := hU (j - 1) hj
  refine ⟨b + 2, fun v hv => hb ?_⟩
  rcases hv with rfl | ⟨n, rfl, hl, hgt⟩
  · exact Or.inl rfl
  · have hne : n - 1 ≠ -1 := by
      intro h; have hn0 : n = 0 := by omega
      subst hn0; simp at hgt; omega
    have hgt' : (b : ℤ) < |n - 1| := by
      rcases le_or_gt 0 n with h0 | h0
      · rw [abs_of_nonneg h0] at hgt; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg h0] at hgt; rw [abs_of_neg (by omega)]; omega
    refine Or.inr ⟨n - 1, rfl, ?_, hgt'⟩
    have hsucc := tailLabel_succ d (n := n - 1) hne
    rw [sub_add_cancel] at hsucc
    rw [hl] at hsucc
    have := congrArg (· - 1) hsucc
    simpa using this.symm

/-- The shift homeomorphism `L : KMark d ≃ₜ KMark d` (§3.1). -/
def shift : KMark d ≃ₜ KMark d where
  toFun := shiftFun
  invFun := unshiftFun
  left_inv := fun v => by cases v <;> simp [shiftFun, unshiftFun]
  right_inv := fun v => by cases v <;> simp [shiftFun, unshiftFun]
  continuous_toFun := continuous_shiftFun
  continuous_invFun := continuous_unshiftFun

theorem shift_iterate_pt (n : ℤ) (k : ℕ) : (shift (d := d))^[k] (pt n) = pt (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [shift, shiftFun]
    ring_nf

theorem shift_iterate_lim (j : Fin d) (k : ℕ) :
    (shift (d := d))^[k] (lim j) = lim (j + Fin.ofNat d k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change lim (j + Fin.ofNat d k + 1) = lim (j + Fin.ofNat d (k + 1))
    congr 1
    rw [add_assoc]
    congr 1
    ext; simp [Fin.val_add, Nat.add_mod]

/-! ### The Borel phase `φ` and nonexistence of a continuous phase (§3.1) -/

/-- The Borel phase `φ : KMark d → Fin d`: `φ(x_n) = n mod d`, `φ(p_j) = j` (§3.1). -/
def phase : KMark d → Fin d
  | pt n => zModFin d n
  | lim j => j

theorem phase_shift (v : KMark d) : phase (shift v) = phase v + 1 := by
  cases v with
  | pt n => exact zModFin_add_one d n
  | lim j => rfl

theorem phase_shift_iterate (v : KMark d) (k : ℕ) :
    phase ((shift (d := d))^[k] v) = phase v + Fin.ofNat d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', phase_shift, ih, add_assoc]
    congr 1
    ext; simp [Fin.val_add, Nat.add_mod]

theorem isBorelMap_phase [MeasurableSpace (KMark d)] [BorelSpace (KMark d)] :
    IsBorelMap (phase (d := d)) := by
  intro a
  have hcount : (phase (d := d) ⁻¹' {a}).Countable := Set.to_countable _
  have hEq : phase (d := d) ⁻¹' {a} = ⋃ v ∈ phase (d := d) ⁻¹' {a}, ({v} : Set (KMark d)) := by
    ext v; simp
  rw [hEq]
  exact MeasurableSet.biUnion hcount fun v _ => isClosed_singleton.measurableSet

/-- Every shift block `{v, L v, ..., L^{d-1} v}` contains a unique element of phase `0` (§3.1). -/
theorem existsUnique_phase_zero (v : KMark d) :
    ∃! r : Fin d, phase ((shift (d := d))^[r.val] v) = 0 := by
  let r0 : Fin d := -phase v
  refine ⟨r0, ?_, ?_⟩
  · dsimp only
    rw [phase_shift_iterate]
    have hcast : Fin.ofNat d r0.val = r0 := by ext; simp
    rw [hcast]
    simp [r0]
  · intro r hr
    rw [phase_shift_iterate] at hr
    have hr' : Fin.ofNat d r.val = -phase v := eq_neg_of_add_eq_zero_right hr
    have hcast : Fin.ofNat d r.val = r := by ext; simp
    rw [← hcast, hr']

/-- The finite limit orbit `{lim j | j : Fin d}` is closed and `shift`-invariant (§8.3). -/
def limOrbit (d : ℕ) : Set (KMark d) := Set.range lim

theorem isClosed_limOrbit : IsClosed (limOrbit d) :=
  (Set.finite_range lim).isClosed

theorem isOpen_ptOrbit : IsOpen (limOrbit d)ᶜ :=
  isClosed_limOrbit.isOpen_compl

/-- **§3.1**: No continuous (locally constant) function `ψ : KMark d → Fin d` satisfies
`ψ(L v) = ψ(v) + 1` for all `v` (when `d ≥ 2`). -/
theorem no_continuous_phase (hd : 2 ≤ d) :
    ¬ ∃ ψ : KMark d → Fin d, IsLocallyConstant ψ ∧ ∀ v, ψ (shift v) = ψ v + 1 := by
  rintro ⟨ψ, hlc, hstep⟩
  have hofNat_succ : ∀ k : ℕ, Fin.ofNat d (k + 1) = Fin.ofNat d k + 1 := fun k => by
    ext; simp [Fin.val_add, Nat.add_mod]
  -- On `pt n`, induction in both directions gives `ψ (pt n) = ψ (pt 0) + zModFin d n`.
  have hpt : ∀ n : ℤ, ψ (pt n) = ψ (pt 0) + zModFin d n := by
    intro n
    have hpos : ∀ k : ℕ, ψ (pt k) = ψ (pt 0) + Fin.ofNat d k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hstep (pt k)
        change ψ (pt ((k : ℤ) + 1)) = ψ (pt k) + 1 at h1
        rw [Nat.cast_succ, h1, ih, hofNat_succ, add_assoc]
    have hneg : ∀ k : ℕ, ψ (pt (-(k : ℤ))) = ψ (pt 0) - Fin.ofNat d k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hstep (pt (-((k + 1 : ℕ) : ℤ)))
        change ψ (pt (-((k + 1 : ℕ) : ℤ) + 1)) = ψ (pt (-((k + 1 : ℕ) : ℤ))) + 1 at h1
        have heq : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
        rw [heq, ih] at h1
        have := congrArg (· - 1) h1
        simp only [add_sub_cancel_right] at this
        rw [← this, hofNat_succ, sub_add_eq_sub_sub]
    have hzmod_nat : ∀ k : ℕ, zModFin d k = Fin.ofNat d k := fun k => by
      ext; simp only [zModFin, Fin.val_ofNat]
      zify
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne d)))]
    have hzmod_neg : ∀ k : ℕ, zModFin d (-(k : ℤ)) = -Fin.ofNat d k := fun k => by
      have hsum : zModFin d (-(k : ℤ)) + zModFin d k = 0 := by
        induction k with
        | zero => ext; simp [zModFin]
        | succ k ih =>
          have h1 : (-(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
          have hs := zModFin_add_one d (-(k + 1 : ℕ) : ℤ)
          rw [h1] at hs
          have hk1 : zModFin d ((k + 1 : ℕ) : ℤ) = zModFin d (k : ℤ) + 1 := by
            simpa [Nat.cast_succ] using zModFin_add_one d (k : ℤ)
          rw [hk1]
          calc zModFin d (-(k + 1 : ℕ) : ℤ) + (zModFin d (k : ℤ) + 1)
              = (zModFin d (-(k + 1 : ℕ) : ℤ) + 1) + zModFin d (k : ℤ) := by abel
            _ = zModFin d (-(k : ℤ)) + zModFin d (k : ℤ) := by rw [← hs]
            _ = 0 := ih
      rw [hzmod_nat] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    cases n with
    | ofNat k => rw [Int.ofNat_eq_natCast, hpos k, hzmod_nat k]
    | negSucc k =>
      have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      rw [this, hneg (k + 1), hzmod_neg (k + 1), sub_eq_add_neg]
  -- By local constancy at `lim 0`, `ψ` is constant on `tailNbhd 0 b` for some `b`.
  have hopen : IsOpen (ψ ⁻¹' {ψ (lim 0)}) := (hlc.isClopen_fiber (ψ (lim 0))).isOpen
  obtain ⟨b, hb⟩ := hopen 0 rfl
  let N : ℕ := (b + 1) * d
  have hN : b < N := by
    have : 2 ≤ d := hd
    simp only [N]; nlinarith
  have hpos_mem : pt ((N : ℤ) + 1) ∈ tailNbhd (0 : Fin d) b := by
    refine Or.inr ⟨(N : ℤ) + 1, rfl, ?_, ?_⟩
    · rw [tailLabel_nonneg d (by omega)]
      ext; simp [zModFin, N]
    · have : (0 : ℤ) ≤ (N : ℤ) + 1 := by omega
      rw [abs_of_nonneg this]; omega
  have hneg_mem : pt (-(N : ℤ)) ∈ tailNbhd (0 : Fin d) b := by
    refine Or.inr ⟨-(N : ℤ), rfl, ?_, ?_⟩
    · have hNpos : 0 < N := by omega
      rw [tailLabel_neg d (by omega)]
      ext
      have hdiv : (d : ℤ) ∣ (-(N : ℤ)) := ⟨-(b + 1 : ℤ), by simp [N]; ring⟩
      simp [zModFin, Int.emod_eq_zero_of_dvd hdiv]
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg N)]; omega
  have h1 : ψ (pt ((N : ℤ) + 1)) = ψ (lim 0) := hb hpos_mem
  have h2 : ψ (pt (-(N : ℤ))) = ψ (lim 0) := hb hneg_mem
  rw [hpt, hpt] at h1 h2
  have heq : zModFin d ((N : ℤ) + 1) = zModFin d (-(N : ℤ)) :=
    add_left_cancel (h1.trans h2.symm)
  have hz1 : zModFin d ((N : ℤ) + 1) = (1 : Fin d) := by
    rw [zModFin_add_one]
    have h0 : zModFin d (N : ℤ) = 0 := by ext; simp [zModFin, N]
    rw [h0, zero_add]
  have hz2 : zModFin d (-(N : ℤ)) = (0 : Fin d) := by
    have hdiv : (d : ℤ) ∣ (-(N : ℤ)) := ⟨-(b + 1 : ℤ), by simp [N]; ring⟩
    ext; simp [zModFin, Int.emod_eq_zero_of_dvd hdiv]
  rw [hz1, hz2] at heq
  have h10 : (1 : ℕ) % d = 0 := congrArg Fin.val heq
  rw [Nat.mod_eq_of_lt (by omega)] at h10
  omega

end KMark
end Paper3
