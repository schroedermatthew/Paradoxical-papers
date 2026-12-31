import Paper5.Charges
import Paper5.Period

/-!
# Integration on compact factors

A section of a locally constant function varies locally constantly as a whole.
This gives (7) and the interchange identity needed for Lemma 3.
-/

noncomputable section

namespace Paper5

open Topology Filter ClopenCharge

variable {Γ Δ X Y R A : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem locallyConstant_slices [CompactSpace Y] {f : X × Y → A}
    (hf : IsLocallyConstant f) : IsLocallyConstant fun x y => f (x, y) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : IsOpen {p : X × Y | f p = f (x, p.2)} :=
    (hf.prodMk (hf.comp_continuous (continuous_const.prodMk continuous_snd))) {p | p.1 = p.2}
  obtain ⟨u, v, hu, _, hxu, hyv, he⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) isCompact_univ h
      (by rintro ⟨_, _⟩ ⟨rfl : _ = x, _⟩; rfl)
  filter_upwards [hu.mem_nhds (hxu rfl)] with z hz
  exact funext fun y => he (a := (z, y)) ⟨hz, hyv trivial⟩

def slices [CompactSpace Y] (f : LocallyConstant (X × Y) A) :
    LocallyConstant X (LocallyConstant Y A) where
  toFun x := ⟨_, f.isLocallyConstant.comp_continuous (continuous_const (y := x) |>.prodMk continuous_id)⟩
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(locallyConstant_slices f.isLocallyConstant).eventually_eq x] with y hy
    exact LocallyConstant.coe_injective hy

variable [Group Γ] [Group Δ] [MulAction Γ X] [ContinuousConstSMul Γ X]

namespace Charge

section Integral

variable [CompactSpace X] [CommRing R]

def leftMul (a : R) : R →+ R :=
  { toFun := (a * ·), map_zero' := mul_zero _, map_add' := mul_add a }

def integral (μ : Charge Γ X R) : LocallyConstant X R →+ R where
  toFun f := μ.toClopen.weighted f leftMul
  map_zero' := by
    rw [μ.toClopen.weighted_const _ _ 0 (fun _ => rfl)]
    exact zero_mul _
  map_add' f p := μ.toClopen.weighted_add f p leftMul add_mul

theorem integral_const (μ : Charge Γ X R) (r : R) :
    μ.integral (LocallyConstant.const X r) = r := by
  change μ.toClopen.weighted _ leftMul = r
  rw [μ.toClopen.weighted_const _ _ r (fun _ => rfl)]
  exact mul_one _

theorem integral_smul (μ : Charge Γ X R) (r : R) (f : LocallyConstant X R) :
    μ.integral (r • f) = r * μ.integral f := by
  change μ.toClopen.weighted (r • f) leftMul = r * μ.toClopen.weighted f leftMul
  rw [μ.toClopen.refine_weighted _ f (r * ·) (fun _ => rfl), weighted, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem integral_inv (μ : Charge Γ X R) (g : Γ) (f p : LocallyConstant X R)
    (hp : ∀ x, p x = f (g • x)) : μ.integral p = μ.integral f :=
  μ.toClopen.weighted_inv g f p hp leftMul

variable [CompactSpace Y] [MulAction Δ Y] [ContinuousConstSMul Δ Y]

theorem interchange (μ : Charge Γ X R) (ν : Charge Δ Y R) (f : LocallyConstant (X × Y) R) :
    μ.integral ((slices f).map ν.integral) =
      ν.integral ((slices (f.comap ⟨Prod.swap, continuous_swap⟩)).map μ.integral) := by
  let p := slices f
  let q := slices (f.comap ⟨Prod.swap, continuous_swap⟩)
  have he : q.map μ.integral = ∑ a ∈ values p, μ.toClopen.val (cell p a) • a := by
    ext y
    change μ.toClopen.weighted (q y) leftMul = _
    rw [μ.toClopen.refine_weighted _ p (fun a => a y) (fun _ => rfl), sum_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm (a y) _
  change μ.toClopen.weighted (p.map ν.integral) leftMul = ν.integral (q.map μ.integral)
  rw [he, map_sum, μ.toClopen.refine_weighted _ p ν.integral (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro a _
  rw [ν.integral_smul]
  exact mul_comm _ _

end Integral

section Projection

variable [MulAction Γ Y] [ContinuousConstSMul Γ Y] [CompactSpace Y]

def project (μ : Charge Γ Y ℤ) : C(X × Y, ℤ) →+ C(X, ℤ) where
  toFun f := ((slices (asLocal f)).map fun a => μ.val a.toContinuousMap).toContinuousMap
  map_zero' := by ext x; exact map_zero μ.val
  map_add' f h := by
    ext x
    exact map_add μ.val ((slices (asLocal f) x).toContinuousMap)
      ((slices (asLocal h) x).toContinuousMap)

theorem project_pull (μ : Charge Γ Y ℤ) (f : C(X × Y, ℤ)) (g : Γ) :
    μ.project (pull g f) = pull g (μ.project f) := by
  ext x
  exact μ.inv g (slices (asLocal f) (g • x)).toContinuousMap

theorem project_mem (μ : Charge Γ Y ℤ) {f : C(X × Y, ℤ)}
    (h : f ∈ differences Γ (X × Y)) : μ.project f ∈ differences Γ X := by
  induction h using AddSubgroup.closure_induction with
  | mem f h =>
    obtain ⟨g, f, rfl⟩ := h
    rw [map_sub, project_pull]
    exact sub_pull_mem _ _
  | zero => rw [map_zero]; exact (differences Γ X).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (differences Γ X).add_mem ha hb
  | neg _ _ h => rw [map_neg]; exact (differences Γ X).neg_mem h

/-- Equation (7). -/
theorem remove_factor (μ : Charge Γ Y ℤ) {m : ℤ}
    (h : m • (1 : C(X × Y, ℤ)) ∈ differences Γ (X × Y)) :
    m • (1 : C(X, ℤ)) ∈ differences Γ X := by
  have h' := μ.project_mem h
  rwa [map_zsmul, show μ.project (1 : C(X × Y, ℤ)) = 1 by ext x; exact μ.unit] at h'

theorem period_prod (μ : Charge Γ Y ℤ) : period Γ (X × Y) = period Γ X := by
  apply Nat.dvd_antisymm (period_dvd_of_map ⟨Prod.fst, continuous_fst⟩ (fun _ _ => rfl))
  rw [← Int.natCast_dvd_natCast, period_dvd_iff]
  exact μ.remove_factor ((period_dvd_iff Γ _ _).mp dvd_rfl)

end Projection

end Charge

section Pair
variable [CompactSpace X] [CompactSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y] [CommRing R]

/-- Binary form of Lemma 3(a). Integrate first in the second variable. -/
def Charge.pair (μ : Charge Γ X R) (ν : Charge Γ Y R) : Charge Γ (X × Y) R := by
  let F := fun f : C(X × Y, ℤ) =>
    (slices (ClopenCharge.asLocal f)).map (fun a => ν.val a.toContinuousMap)
  have hz : F 0 = 0 := by ext x; exact map_zero ν.val
  have ha (f g) : F (f + g) = F f + F g := by
    ext x
    exact map_add ν.val (slices (ClopenCharge.asLocal f) x).toContinuousMap
      (slices (ClopenCharge.asLocal g) x).toContinuousMap
  refine ⟨⟨⟨fun f => μ.integral (F f), by simp [hz]⟩, fun f g => (congrArg μ.integral (ha f g)).trans (map_add μ.integral _ _)⟩, ?_, ?_⟩
  · change μ.integral (F 1) = 1
    rw [show F 1 = LocallyConstant.const X 1 by ext; exact ν.unit, μ.integral_const]
  · intro g f
    apply μ.integral_inv g (F f) (F (pull g f))
    exact fun x => ν.inv g (slices (ClopenCharge.asLocal f) (g • x)).toContinuousMap

/-- On integer functions the ring-valued sum is the original charge (3). -/
theorem Charge.integral_cast (μ : Charge Γ X R) (u : C(X,ℤ)) :
    μ.integral ((asLocal u).map (Int.cast : ℤ → R)) = μ.val u := by
  change μ.toClopen.weighted _ Charge.leftMul = μ.val u
  rw [μ.toClopen.refine_weighted _ (asLocal u) (Int.cast : ℤ → R) (fun _ => rfl),
    ← integration_restrict μ u, ClopenCharge.formula]
  exact Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm

/-- The slice formula after (7) gives the box value for two factors. -/
theorem Charge.pair_product (μ : Charge Γ X R) (ν : Charge Γ Y R)
    (f : C(X × Y,ℤ)) (u : C(X,ℤ)) (v : C(Y,ℤ)) (h : ∀ x y, f (x,y) = u x * v y) :
    (μ.pair ν).val f = μ.val u * ν.val v := by
  let p := (slices (asLocal f)).map (fun a => ν.val a.toContinuousMap)
  have eq : p = ν.val v • (asLocal u).map (Int.cast : ℤ → R) := by
    ext x
    have row : (slices (asLocal f) x).toContinuousMap = u x • v := by
      ext y
      change f (x,y) = u x • v y
      simp only [h,zsmul_eq_mul,Int.cast_id]
    change ν.val (slices (asLocal f) x).toContinuousMap = ν.val v * (u x : R)
    rw [row,map_zsmul,zsmul_eq_mul,mul_comm]
  change μ.integral p = _
  rw [eq,μ.integral_smul,μ.integral_cast,mul_comm]
end Pair
end Paper5

