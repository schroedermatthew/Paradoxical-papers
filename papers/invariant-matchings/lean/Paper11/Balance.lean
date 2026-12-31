import Paper11.Links
import Paper11.NameLoads

/-!
# Paper 11: integrating a locally constant load against a charge (Section 8.3)

Let a locally constant load have the sum `k` at every vertex. Integrate these sums against a charge over the two sides and subtract. An edge that preserves the
charge contributes nothing, because its ends lie on different sides and carry the same load. An edge that misses some point masses contributes the values of the load at
these points.
-/

namespace Paper11

open Set Function

namespace Charge

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A] (κ κ' : Charge X A)

/-- The integral of an integer valued function against a charge. -/
noncomputable def total (f : X → ℤ) : A := κ.int (smulAddHom ℤ A).flip f

theorem total_eq_sum {ι : Type*} [Fintype ι] (f : X → ℤ) (P : ι → Set X) (hP : ∀ i, IsClopen (P i)) (hd : Pairwise (Disjoint on P)) (hc : ⋃ i, P i = univ)
    (b : ι → ℤ) (hf : ∀ i, ∀ x ∈ P i, f x = b i) : κ.total f = ∑ i, b i • κ (P i) := κ.int_eq_sum _ f P hP hd hc b hf

theorem total_indicator {U : Set X} (hU : IsClopen U) (b : ℤ) [DecidablePred (· ∈ U)] : κ.total (fun x => if x ∈ U then b else 0) = b • κ U := by
  refine Eq.trans ?_ (κ.int_indicator (smulAddHom ℤ A).flip hU b)
  change κ.int _ _ = κ.int _ _
  congr 1
  funext x
  congr

theorem total_sum [CompactSpace X] {ι : Type*} (s : Finset ι) (f : ι → X → ℤ) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    κ.total (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, κ.total (f i) := κ.int_sum _ s f hf

/-- Two charges that agree on the clopen subsets of `S` give the same integral for a function that vanishes off `S`. -/
theorem total_congr {S : Set X} {f : X → ℤ} (hf : IsLocallyConstant f) (h0 : ∀ x ∉ S, f x = 0) (h : ∀ U ⊆ S, IsClopen U → κ U = κ' U) : κ.total f = κ'.total f := by
  refine finsum_congr fun b => ?_
  by_cases hb : b = 0
  · subst hb
    change (0 : ℤ) • κ (f ⁻¹' {0}) = (0 : ℤ) • κ' (f ⁻¹' {0})
    rw [zero_smul, zero_smul]
  · have h1 : κ (f ⁻¹' {b}) = κ' (f ⁻¹' {b}) := h _ (fun x hx => by_contra fun h' => hb ((Eq.symm hx).trans (h0 x h'))) (hf.isClopen_fiber b)
    change b • κ (f ⁻¹' {b}) = b • κ' (f ⁻¹' {b})
    rw [h1]

theorem total_sub [CompactSpace X] {f : X → ℤ} (hf : IsLocallyConstant f) : (κ - κ').total f = κ.total f - κ'.total f := by
  obtain ⟨n, P, b, h1, -, h2, h3, h4, -⟩ := hf.exists_levels
  rw [total_eq_sum _ f P h1 h2 h3 b h4, total_eq_sum _ f P h1 h2 h3 b h4, total_eq_sum _ f P h1 h2 h3 b h4, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _

theorem total_charge_sum [CompactSpace X] {ι : Type*} [Fintype ι] (κ : ι → Charge X A) {f : X → ℤ} (hf : IsLocallyConstant f) :
    (Charge.sum κ).total f = ∑ i, (κ i).total f := by
  obtain ⟨n, P, b, h1, -, h2, h3, h4, -⟩ := hf.exists_levels
  rw [total_eq_sum _ f P h1 h2 h3 b h4, Finset.sum_congr rfl fun i _ => total_eq_sum (κ i) f P h1 h2 h3 b h4, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Charge.sum_apply, Finset.smul_sum]

theorem total_dirac (x : X) (a : A) (f : X → ℤ) : (dirac x a).total f = f x • a := by
  refine (finsum_eq_single _ (f x) fun b hb => ?_).trans ?_
  · change b • dirac x a (f ⁻¹' {b}) = 0
    rw [dirac_of_notMem (fun h => hb (Eq.symm h)), smul_zero]
  · change f x • dirac x a (f ⁻¹' {f x}) = _
    rw [dirac_of_mem rfl]

theorem total_push {Y : Type*} [TopologicalSpace Y] {g : X → Y} (hg : Continuous g) (f : Y → ℤ) : (κ.push hg).total f = κ.total (f ∘ g) := rfl

theorem total_zero (f : X → ℤ) : (0 : Charge X A).total f = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
  change b • (0 : A) = 0
  rw [smul_zero]

end Charge

namespace Paint

variable {I X C : Type} [TopologicalSpace X] [Fintype I] [CompactSpace X] {M : Sys I X} (Q : Paint M C) {G : Type*} [AddCommGroup G]

/-- The part of a load on the side 0. -/
def left (f : I → X → ℕ) (n : I) (x : X) : ℤ := if Q.side x = false then (f n x : ℤ) else 0
/-- The part of a load on the side 1. -/
def right (f : I → X → ℕ) (n : I) (x : X) : ℤ := if Q.side x = true then (f n x : ℤ) else 0

omit [Fintype I] [CompactSpace X] in
theorem left_lc {f : I → X → ℕ} (hf : ∀ n, IsLocallyConstant (f n)) (n : I) : IsLocallyConstant (Q.left f n) :=
  Q.side_lc.comp₂ (hf n) fun s v => if s = false then (v : ℤ) else 0

omit [Fintype I] [CompactSpace X] in
theorem right_lc {f : I → X → ℕ} (hf : ∀ n, IsLocallyConstant (f n)) (n : I) : IsLocallyConstant (Q.right f n) :=
  Q.side_lc.comp₂ (hf n) fun s v => if s = true then (v : ℤ) else 0

/-- **The balance of a locally constant load.** The edge `n` misses the charge `D n`. -/
theorem balance (hM : M.Top) {κ : Charge X G} {D : I → Charge X G}
    (hD : ∀ n, ∀ U ⊆ M.act n ∩ {x | Q.side x = false}, IsClopen U → κ (M.t n ⁻¹' U) = κ U - D n U) {k : ℕ} {f : I → X → ℕ} (hf : Perfect M k f)
    (hlc : ∀ n, IsLocallyConstant (f n)) :
    (k : ℤ) • (κ {x | Q.side x = false} - κ {x | Q.side x = true}) = ∑ n, (D n).total (Q.left f n) := by
  classical
  -- the integrals of the sums over the two sides
  have h1 : κ.total (fun x => ∑ n, Q.left f n x) = (k : ℤ) • κ {x | Q.side x = false} := by
    rw [← Charge.total_indicator κ (Q.side_lc.isClopen_fiber false)]
    congr 1
    funext x
    by_cases hx : Q.side x = false
    · rw [ite_eq_left (show x ∈ {x | Q.side x = false} from hx), ← hf.total x, Nat.cast_sum]
      exact Finset.sum_congr rfl fun n _ => ite_eq_left hx
    · rw [ite_eq_right (show x ∉ {x | Q.side x = false} from hx)]
      exact Finset.sum_eq_zero fun n _ => ite_eq_right hx
  have h2 : κ.total (fun x => ∑ n, Q.right f n x) = (k : ℤ) • κ {x | Q.side x = true} := by
    rw [← Charge.total_indicator κ (Q.side_lc.isClopen_fiber true)]
    congr 1
    funext x
    by_cases hx : Q.side x = true
    · rw [ite_eq_left (show x ∈ {x | Q.side x = true} from hx), ← hf.total x, Nat.cast_sum]
      exact Finset.sum_congr rfl fun n _ => ite_eq_left hx
    · rw [ite_eq_right (show x ∉ {x | Q.side x = true} from hx)]
      exact Finset.sum_eq_zero fun n _ => ite_eq_right hx
  -- each edge by itself
  have h3 : ∀ n, κ.total (Q.right f n) = κ.total (Q.left f n) - (D n).total (Q.left f n) := fun n => by
    have h4 : Q.right f n = Q.left f n ∘ M.t n := funext fun x => by
      by_cases hx : x ∈ M.act n
      · rw [comp_apply, left, right, Q.changes n x hx, hf.inv n x hx]
        cases Q.side x <;> rfl
      · have h5 : f n x = 0 := hf.off n x hx
        rw [comp_apply, (M.inv n).off x hx, left, right, h5, Nat.cast_zero, ite_self, ite_self]
    rw [h4, ← Charge.total_push κ (hM.cont n), ← Charge.total_sub _ _ (Q.left_lc hlc n)]
    refine Charge.total_congr _ _ (Q.left_lc hlc n) (S := M.act n ∩ {x | Q.side x = false}) (fun x hx => ?_) fun U hU hUc => hD n U hU hUc
    rw [left]
    by_cases h5 : Q.side x = false
    · rw [ite_eq_left h5, hf.off n x fun h6 => hx ⟨h6, h5⟩, Nat.cast_zero]
    · exact ite_eq_right h5
  rw [smul_sub, ← h1, ← h2, Charge.total_sum _ _ _ fun n _ => Q.left_lc hlc n, Charge.total_sum _ _ _ fun n _ => Q.right_lc hlc n,
    Finset.sum_congr rfl fun n _ => h3 n, Finset.sum_sub_distrib, sub_sub_cancel]

end Paint

end Paper11
