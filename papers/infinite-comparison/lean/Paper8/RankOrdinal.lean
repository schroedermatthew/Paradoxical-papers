import Paper8.RankHyper
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-! §7.4. The quotient criterion used in RankHyper is equivalent to
reaching the group in the transfinite upper central series. For a
countable group a countable ordinal suffices. -/

open OrdinalApprox
open scoped commutatorElement
noncomputable section
namespace Paper8.Hypercentral

variable (K : Type) [Group K]

/-- A monotone operator on *all* subgroups. On normal subgroups
this is exactly the inverse image of the center of the quotient. -/
def nextCenter : Subgroup K →o Subgroup K where
  toFun M := Subgroup.normalClosure {x : K | ∀ y : K, ⁅x,y⁆ ∈ M}
  monotone' := fun _ _ h => Subgroup.normalClosure_mono (fun _ hx y => h (hx y))

theorem next_eq (M : Subgroup K) [M.Normal] :
    nextCenter K M = M.upperCentralSeriesStep := by
  have norm : M.upperCentralSeriesStep.Normal := by
    rw [Subgroup.upperCentralSeriesStep_eq_comap_center]
    infer_instance
  exact Subgroup.normalClosure_eq_self M.upperCentralSeriesStep

/-- The transfinite upper central series, defined by ordinal iteration. -/
def upper (a : Ordinal.{0}) := lfpApprox (nextCenter K) ⊥ a

theorem upper_mono : Monotone (upper K) := lfpApprox_mono_right _

theorem upper_zero : upper K 0 = ⊥ := lfpApprox_zero _

theorem upper_limit {a : Ordinal.{0}} (ha : Order.IsSuccLimit a) :
    upper K a = ⨆ b : Set.Iio a, upper K b.val := lfpApprox_of_isSuccLimit _ ha

theorem upper_normal (a : Ordinal.{0}) : (upper K a).Normal := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [upper_zero]; infer_instance
  | add_one a _ =>
    unfold upper
    rw [lfpApprox_add_one _ bot_le]
    exact Subgroup.normalClosure_normal
  | limit a ha ih =>
    rw [upper_limit K ha]
    exact @Subgroup.iSup_normal K _ _ _ (fun b => ih b.val b.property)

theorem upper_succ (a : Ordinal.{0}) :
    upper K (a + 1) = @Subgroup.upperCentralSeriesStep K _ (upper K a) (upper_normal K a) := by
  let : (upper K a).Normal := upper_normal K a
  exact (lfpApprox_add_one (nextCenter K) bot_le a).trans (next_eq K (upper K a))

theorem upper_characteristic (a : Ordinal.{0}) : (upper K a).Characteristic := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [upper_zero]; infer_instance
  | add_one a ih =>
    rw [upper_succ]
    let : (upper K a).Normal := upper_normal K a
    infer_instance
  | limit a ha ih =>
    rw [upper_limit K ha]
    let : ∀ b : Set.Iio a, (upper K b.val).Characteristic := fun b => ih _ b.property
    infer_instance

theorem finite_stages (n : ℕ) : upper K n = Subgroup.upperCentralSeries K n := by
  induction n with
  | zero => rw [Nat.cast_zero,upper_zero,Subgroup.upperCentralSeries_zero]
  | succ n ih =>
    rw [Nat.cast_succ,upper_succ]
    ext x
    rw [Subgroup.mem_upperCentralSeriesStep,Subgroup.mem_upperCentralSeries_succ_iff,ih]

theorem mem_upper_limit {a : Ordinal.{0}} (ha : Order.IsSuccLimit a) (x : K) :
    x ∈ upper K a ↔ ∃ b < a, x ∈ upper K b := by
  let : Nonempty (Set.Iio a) := ⟨⟨0,ha.bot_lt⟩⟩
  have dir : Directed (· ≤ ·) (fun b : Set.Iio a => upper K b.val) :=
    (show Monotone (fun b : Set.Iio a => upper K b.val) from
      fun _ _ h => upper_mono K h).directed_le
  rw [upper_limit K ha,Subgroup.mem_iSup_of_directed dir]
  exact ⟨fun ⟨b,h⟩ => ⟨b.val,b.property,h⟩,fun ⟨b,h,h'⟩ => ⟨⟨b,h⟩,h'⟩⟩

theorem upper_top_iff : Hypercentral K ↔ ∃ a, upper K a = ⊤ := by
  constructor
  · intro h
    let F := nextCenter K
    have fix : F (OrderHom.lfp F) = OrderHom.lfp F := F.map_lfp
    have norm : (OrderHom.lfp F).Normal := by
      rw [← fix]
      exact Subgroup.normalClosure_normal
    obtain ⟨a,ha⟩ := lfp_mem_range_lfpApprox F
    refine ⟨a,ha.trans ?_⟩
    by_contra hn
    obtain ⟨x,hx,hc⟩ := h _ norm (lt_top_iff_ne_top.mpr hn)
    apply hx
    rw [← fix]
    exact Subgroup.subset_normalClosure hc
  · rintro ⟨a,ha⟩ M nm lt
    by_contra hn
    have closed : nextCenter K M ≤ M := by
      apply Subgroup.normalClosure_le_normal
      exact fun x hx => by_contra (fun h => hn ⟨x,h,hx⟩)
    have le : ∀ b, upper K b ≤ M := by
      intro b
      induction b using Ordinal.limitRecOn with
      | zero => rw [upper_zero]; exact bot_le
      | add_one b ih =>
        unfold upper
        rw [lfpApprox_add_one _ bot_le]
        exact ((nextCenter K).monotone ih).trans closed
      | limit b hb ih =>
        rw [upper_limit K hb]
        exact iSup_le (fun i => ih i.val i.property)
    exact lt.not_ge (ha ▸ le a)

/-- One new element at each strict step embeds the predecessors of
the first terminal ordinal into K. -/
theorem countable_height [Countable K] (h : Hypercentral K) :
    ∃ a : Ordinal.{0}, Countable (Set.Iio a) ∧ upper K a = ⊤ := by
  obtain ⟨a,ha,min⟩ := wellFounded_lt.has_min {a | upper K a = ⊤} ((upper_top_iff K).mp h)
  have fresh (b : Set.Iio a) : ∃ x : K, x ∉ upper K b.val ∧
      ∀ y : K, ⁅x,y⁆ ∈ upper K b.val :=
    h _ (upper_normal K _) (lt_top_iff_ne_top.mpr (fun e => min _ e b.property))
  choose x hx hc using fresh
  have diff (i j : Set.Iio a) (lt : i < j) : x i ≠ x j := by
    have mem : x i ∈ nextCenter K (upper K i.val) := Subgroup.subset_normalClosure (hc i)
    have le : nextCenter K (upper K i.val) ≤ upper K j.val :=
      apply_lfpApprox_le_lfpApprox_of_lt (nextCenter K) lt
    exact fun e => hx j (e ▸ le mem)
  have inj : Function.Injective x := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (diff i j lt e).elim
    · exact eq
    · exact (diff j i gt e.symm).elim
  exact ⟨a,inj.countable,ha⟩

end Paper8.Hypercentral
