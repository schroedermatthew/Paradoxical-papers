import PadicSeparation.Valuation
import PadicSeparation.Reduced

/-! §4.2. Apply (9) and (14) beyond the last bad dyadic scale. -/
noncomputable section
open Filter Polynomial
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

def loss (p : ℕ) (a : ℝ) (N : ℕ) :=
  (a+1) * Real.logb p N + Real.logb p 2 / 2

/-- The input from the discriminant calculation, uniform over factors.
Only the local congruence and a nonzero witness satisfying (14) are used. -/
def Discriminants (p : ℕ) [Fact p.Prime] (a : ℝ) :=
  ∀ N : ℕ, 2 ≤ N → ∀ F : ℤ[X], Irreducible F → 1 ≤ F.natDegree → F.natDegree ≤ N →
    M F ≤ bound a N → ∀ x : ℤ_[p], ∃ Δ G : ℤ_[p], Δ ≠ 0 ∧
      F.aeval x ∣ Δ - (F.derivative.aeval x)^2 * G ∧
      (Δ.valuation:ℝ) ≤ 2 * F.natDegree * loss p a N

theorem bound_mono {a : ℝ} (ha : 0 ≤ a) {N D : ℕ} (h : N ≤ D) :
    bound a N ≤ bound a D :=
  mul_le_mul (Real.sqrt_le_sqrt (by gcongr))
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) ha) (by positivity) (by positivity)

def Individual (a τ : ℝ) (x : ℤ_[p]) (N : ℕ) :=
  ∀ F : ℤ[X], Irreducible F → 1 ≤ F.natDegree → F.natDegree ≤ N → M F ≤ bound a N →
    F.aeval x ≠ 0 ∧ ((F.aeval x).valuation:ℝ) ≤
      τ * (F.natDegree+2:ℝ) * (Real.logb p N + Real.logb p 2) +
      F.natDegree * loss p a N

theorem factor_step {a τ : ℝ} {x : ℤ_[p]} (ha : 0 ≤ a) (ht : a+1 < τ)
    (input : Discriminants p a) {N k : ℕ} (hn : 2 ≤ N)
    (lo : N ≤ 2^k) (hi : 2^k ≤ 2*N)
    (late : loss p a N ≤ τ * Real.logb p N)
    (out : x ∉ ⋃ i, cover a τ k i) : Individual a τ x N := by
  intro F irr d dn sm
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have tp : 0 < τ := by linarith
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have nl := Real.logb_nonneg pp np
  have l := Real.logb_le_logb_of_le pp (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ (2:ℝ)^k by exact_mod_cast lo)
  have u := Real.logb_le_logb_of_le pp (by positivity : 0 < (2:ℝ)^k)
    (show (2:ℝ)^k ≤ 2*N by exact_mod_cast hi)
  rw [Real.logb_mul (by positivity) (by positivity),add_comm] at u
  obtain ⟨Δ,G,nz,e,v⟩ := input N hn F irr d dn sm x
  let b := τ * evenAbove F.natDegree * Real.logb p ((2:ℝ)^k)
  have half : (Δ.valuation:ℝ) ≤ 2*b := by
    refine v.trans ((mul_le_mul_of_nonneg_left late (by positivity : 0 ≤ 2*(F.natDegree:ℝ))).trans ?_)
    rw [show 2 * (F.natDegree:ℝ) * (τ * Real.logb p N) =
      2 * (τ * F.natDegree * Real.logb p N) by ring]
    unfold b
    have le : F.natDegree ≤ evenAbove F.natDegree := by unfold evenAbove; omega
    gcongr
  have o (y : ℤ_[p]) (z : aeval y F = 0) : ¬ (⌈b⌉₊:ℕ∞) ≤ ν (x-y) := by
    have m : y ∈ centers p a (2^k) F.natDegree := (mem_centers p).mpr
      ⟨F,rfl,d,irr.isPrimitive (by omega),irr,sm.trans (bound_mono ha lo),z⟩
    exact fun near => out (Set.mem_iUnion.mpr
      ⟨⟨⟨_,Nat.lt_succ_of_le (dn.trans lo)⟩,⟨y,m⟩⟩,near⟩)
  obtain ⟨ne,w⟩ := root_outside nz e half o
  refine ⟨ne,w.trans (add_le_add ?_ (by linarith))⟩
  unfold b
  have le : (evenAbove F.natDegree:ℝ) ≤ F.natDegree+2 := by
    exact_mod_cast (show evenAbove F.natDegree ≤ F.natDegree+2 by unfold evenAbove; omega)
  have lp := nl.trans l
  gcongr

theorem eventually_individual {a τ : ℝ} {x : ℤ_[p]} (ha : 0 ≤ a) (ht : a+1 < τ)
    (input : Discriminants p a) (out : x ∉ exceptional p a τ) :
    ∀ᶠ N in atTop, Individual a τ x N := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  rw [exceptional,mem_limsup_iff_frequently_mem,not_frequently] at out
  obtain ⟨k0,hk⟩ := eventually_atTop.1 out
  have lim : Tendsto (fun n : ℕ => Real.logb p n) atTop atTop :=
    (Real.tendsto_logb_atTop pp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2^k0),
    lim.eventually (eventually_ge_atTop ((Real.logb p 2 / 2)/(τ-(a+1))))] with N hn big g
  have gap := (div_le_iff₀ (sub_pos.mpr ht)).mp g
  let k := (Nat.log 2 N).succ
  have l : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have u : 2^k ≤ 2*N := by
    rw [show 2^k = 2*2^(Nat.log 2 N) by rw [← pow_succ']]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have kk : k0 ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (big.trans l)
  exact factor_step ha ht input hn l u (by unfold loss; linarith) (hk k kk)

end PadicSeparation
