import Paper9.EmbedCode
import Paper9.AFHomeomorphism
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Topology.Separation.Regular

/-! An elementary marker proof of the minimal Cantor homeomorphism
case used in §7. Shrinking punctured clopen neighborhoods give
markers eventually missed by every point. First forward hits agree
for a point and its successor whenever the point is not a marker. -/

open Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9
namespace Embed

variable {X : Type} [TopologicalSpace X]

theorem Digits.markers (d : Digits X) [PerfectSpace X] [Nonempty X] :
    ∃ U : ℕ → Set X, (∀ n, IsClopen (U n) ∧ (U n).Nonempty) ∧
      ∀ x, ∀ᶠ n in atTop, x ∉ U n := by
  let x := Classical.arbitrary X
  have exists_marker (n : ℕ) :
      ∃ U : Set X, (IsClopen U ∧ U.Nonempty) ∧ x ∉ U ∧ ∀ y ∈ U, d.code n y = d.code n x := by
    have a := (d.lc n x).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))
    obtain ⟨y,hy,hn⟩ := (a.and (eventually_mem_nhdsWithin (s := {x}ᶜ))).exists
    obtain ⟨m,hm⟩ := (d.separate (show y ≠ x from hn)).exists
    let U := {z | d.code n z = d.code n x ∧ d.code m z = d.code m y}
    have localU : LC (fun z => z ∈ U) := by
      intro z
      filter_upwards [d.lc n z,d.lc m z] with t e f
      simp only [U,Set.mem_ofPred_eq,e,f]
    refine ⟨U,⟨⟨?_,?_⟩,y,hy,rfl⟩,fun h => hm h.2.symm,fun _ h => h.1⟩
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_eventually.mpr
      exact fun z hz => (localU z).mono fun t ht => fun h => hz (Eq.mp ht h)
    · apply isOpen_iff_eventually.mpr
      exact fun z hz => (localU z).mono fun t ht => Eq.mpr ht hz
  choose U h a b using exists_marker
  refine ⟨U,h,fun y => ?_⟩
  by_cases e : y = x
  · exact e.symm ▸ Eventually.of_forall a
  exact (d.separate e).mono fun n hn h => hn (b n y h)

variable (t : X ≃ₜ X)

theorem hit_forward [CompactSpace X] (U : Set X) (hu : IsOpen U)
    (h : ∀ x : X, ∃ n : ℤ, (t ^ n) x ∈ U) :
    ∀ x : X, ∃ n : ℕ, (t ^ n) x ∈ U := by
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ℤ => (t ^ i) ⁻¹' U) (fun i => hu.preimage (t ^ i).continuous)
    (fun x _ => Set.mem_iUnion.mpr (h x))
  let k := F.sup Int.natAbs
  intro x
  obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ ((t ^ k) x)))
  have hi' : i.natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hi
  refine ⟨(i+k).toNat,?_⟩
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_add,zpow_natCast,Homeomorph.mul_apply]
  exact e

theorem first_hit [CompactSpace X] (U : Set X) (hu : IsClopen U)
    (h : ∀ x : X, ∃ n : ℕ, (t ^ n) x ∈ U) :
    ∃ k : X → ℕ, LC k ∧ (Set.range k).Finite ∧
      ∀ x ∉ U, (t ^ k x) x = (t ^ k (t x)) (t x) := by
  let k := fun x => Nat.find (h x)
  have a (x : X) : (t ^ k x) x ∈ U := Nat.find_spec (h x)
  have b (x : X) (n : ℕ) (hn : (t ^ n) x ∈ U) : k x ≤ n := Nat.find_min' _ hn
  have lc : LC k := by
    intro x
    have ep : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (k x + 1),
        ((t ^ i) y ∈ U) = ((t ^ i) x ∈ U) :=
      (Finset.range (k x + 1)).eventually_all.mpr fun i _ => (lc_mem hu).comp (t ^ i).continuous x
    filter_upwards [ep] with y e
    have hx : k y ≤ k x := b y _ ((e _ (Finset.mem_range.mpr (Nat.lt_succ_self _))).symm ▸ a x)
    exact le_antisymm hx (b x _ ((e _ (Finset.mem_range.mpr (by omega : k y < k x + 1))) ▸ a y))
  refine ⟨k,lc,?_,?_⟩
  · exact (isCompact_range (lc.continuous)).finite_of_discrete
  intro x hx
  have le : k x ≤ k (t x) + 1 := b x _ (by rw [pow_succ,Homeomorph.mul_apply]; exact a _)
  have e : k x = k (t x) + 1 := by
    have hk := a x
    cases e : k x with
    | zero => rw [e,pow_zero] at hk; exact (hx hk).elim
    | succ n =>
      rw [e,pow_succ,Homeomorph.mul_apply] at hk
      have := b (t x) n hk
      omega
  rw [e,pow_succ,Homeomorph.mul_apply]

theorem step_iteration {s : ℕ → X → X}
    (h : ∀ x, ∀ᶠ m in atTop, s m x = s m (t x)) (x : X) (j : ℤ) :
    ∀ᶠ m in atTop, s m x = s m ((t ^ j) x) := by
  refine Int.induction_on j ?_ ?_ ?_
  · rw [zpow_zero]
    exact Eventually.of_forall fun _ => rfl
  · intro i ih
    rw [add_comm,zpow_add,zpow_one,Homeomorph.mul_apply]
    filter_upwards [ih,h ((t ^ (i : ℤ)) x)] with n a b
    exact a.trans b
  · intro i ih
    filter_upwards [ih,h ((t ^ (-(i:ℤ)-1)) x)] with n a b
    have e : t ((t ^ (-(i:ℤ)-1)) x) = (t ^ (-(i:ℤ))) x := by
      rw [← Homeomorph.mul_apply]
      have ht := zpow_add t 1 (-(i:ℤ)-1)
      rw [show 1 + (-(i:ℤ)-1) = -(i:ℤ) by omega,zpow_one] at ht
      rw [ht]
    rw [e] at b
    exact a.trans b.symm

end Embed

open Embed

theorem homeomorphism_embeds {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [PerfectSpace X] [Nonempty X] {E : X → X → Prop} (h : SingleHomeomorphism E)
    (hm : ∀ x, Dense {y | E x y}) : EmbedsE0 E := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨U,hu,avoid⟩ := (digits X).markers
  have hit (i : ℕ) (x : X) : ∃ n : ℤ, (t ^ n) x ∈ U i := by
    obtain ⟨y,hy,e⟩ := dense_iff_inter_open.mp (hm x) _ (hu i).1.2 (hu i).2
    obtain ⟨j,rfl⟩ := (ht x y).mp e
    exact ⟨j,hy⟩
  choose k lk fk ek using fun i =>
    first_hit t (U i) (hu i).1 (hit_forward t _ (hu i).1.2 (hit i))
  let : MulAction (Multiplicative ℤ) X := MulAction.compHom X (zpowersHom _ t)
  let : ContinuousConstSMul (Multiplicative ℤ) X :=
    ⟨fun j => (t ^ j.toAdd).continuous⟩
  let g : ℕ → X → Multiplicative ℤ := fun i x => Multiplicative.ofAdd (k i x)
  let s := fun i x => g i x • x
  have eq (i : ℕ) (x : X) : s i x = (t ^ k i x) x := by
    change (t ^ (k i x : ℤ)) x = _
    rw [zpow_natCast]
  have step (x : X) : ∀ᶠ i in atTop, s i x = s i (t x) := by
    filter_upwards [avoid x] with i hi
    rw [eq,eq,ek i x hi]
  have er : E = Orbit (Multiplicative ℤ) (X := X) := by
    funext x y
    rw [propext (ht x y)]
    exact propext ⟨fun ⟨j,hj⟩ => ⟨Multiplicative.ofAdd j,hj⟩, fun ⟨j,hj⟩ => ⟨j.toAdd,hj⟩⟩
  rw [er]
  have : Countable (Multiplicative ℤ) := Countable.of_equiv _ Multiplicative.ofAdd
  apply lemma21
  refine ⟨s,fun i => move_cont ((lk i).map (fun n => Multiplicative.ofAdd (n : ℤ))),?_,?_⟩
  · intro i
    let f := fun n : ℕ => Multiplicative.ofAdd (n : ℤ)
    refine ⟨((fk i).image f).toFinset,fun x => ⟨g i x,?_,rfl⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨_,Set.mem_range_self x,rfl⟩
  · rintro x _ ⟨j,rfl⟩
    exact eventually_atTop.mp (step_iteration t step x j.toAdd)

end Paper9
