import Mathlib.Topology.Metrizable.Urysohn
import Paper3.ClopenCharge
import Paper3.IntervalAlgebra

/-!
# Paper 3, Appendix B.2: Stone space of `IntAlg H`, filling charge, and rotation homeomorphisms

Constructs the Stone space `StoneSpace h1H` of Boolean homomorphisms `IntAlg H → Bool`,
proves `isCantor_stoneSpace` when `H` is countable and dense, transfers `algCharge` to a
filling clopen charge `stoneCharge` of total `π ⟨1, h1H⟩`, and defines the induced rotation
homeomorphisms `rotHomeo`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace MinimalCenter

def StoneSet {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) : Set (IntAlg H → Bool) :=
  {p | p (botA H) = false ∧ p (topA h1H) = true ∧
    (∀ U V, p (unionA U V) = (p U || p V)) ∧
    (∀ U, p (complA h1H U) = !(p U))}
abbrev StoneSpace {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) := {p : IntAlg H → Bool // p ∈ StoneSet h1H}
theorem isClosed_stoneSet {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) : IsClosed (StoneSet h1H) := by
  have h1 : IsClosed {p : IntAlg H → Bool | p (botA H) = false} :=
    isClosed_eq (continuous_apply (botA H)) continuous_const
  have h2 : IsClosed {p : IntAlg H → Bool | p (topA h1H) = true} :=
    isClosed_eq (continuous_apply (topA h1H)) continuous_const
  have h3 : IsClosed {p : IntAlg H → Bool | ∀ U V, p (unionA U V) = (p U || p V)} := by
    have : {p : IntAlg H → Bool | ∀ U V, p (unionA U V) = (p U || p V)} =
        ⋂ U : IntAlg H, ⋂ V : IntAlg H, {p | p (unionA U V) = (p U || p V)} := by ext p; simp
    rw [this]
    exact isClosed_iInter fun U => isClosed_iInter fun V =>
      isClosed_eq (continuous_apply (unionA U V))
        (by
          have h1 : Continuous (fun p : IntAlg H → Bool => (p U, p V)) :=
            (continuous_apply U).prodMk (continuous_apply V)
          have h2 : Continuous (fun q : Bool × Bool => q.1 || q.2) :=
            continuous_of_discreteTopology
          exact h2.comp h1)
  have h4 : IsClosed {p : IntAlg H → Bool | ∀ U, p (complA h1H U) = !(p U)} := by
    have : {p : IntAlg H → Bool | ∀ U, p (complA h1H U) = !(p U)} =
        ⋂ U : IntAlg H, {p | p (complA h1H U) = !(p U)} := by ext p; simp
    rw [this]
    exact isClosed_iInter fun U =>
      isClosed_eq (continuous_apply (complA h1H U))
        (by
          have h2 : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
          exact h2.comp (continuous_apply U))
  have hStone_eq : StoneSet h1H =
      (({p : IntAlg H → Bool | p (botA H) = false} ∩ {p | p (topA h1H) = true}) ∩
        {p | ∀ U V, p (unionA U V) = (p U || p V)}) ∩
        {p | ∀ U, p (complA h1H U) = !(p U)} := by
    ext p; simp [StoneSet, and_assoc]
  rw [hStone_eq]
  exact ((h1.inter h2).inter h3).inter h4
def ev {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : StoneSpace h1H :=
  ⟨fun U => decide (x ∈ U.1), by
    refine ⟨by simp [botA], by simp [topA, hx], fun U V => ?_, fun U => ?_⟩
    · by_cases hU : x ∈ U.1 <;> by_cases hV : x ∈ V.1 <;> simp [unionA, hU, hV]
    · by_cases hU : x ∈ U.1 <;> simp [complA, hx, hU]⟩
def hat {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U : IntAlg H) : Set (StoneSpace h1H) := {p | p.1 U = true}
theorem isClopen_hat {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U : IntAlg H) : IsClopen (hat h1H U) :=
  ⟨isClosed_eq ((continuous_apply U).comp continuous_subtypeVal) continuous_const,
   by
     have h : IsOpen (((fun p : IntAlg H → Bool => p U) ∘ (Subtype.val : StoneSpace h1H → IntAlg H → Bool)) ⁻¹' ({true} : Set Bool)) :=
       (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply U).comp continuous_subtypeVal)
     convert h using 1
     ext p; simp [hat]⟩
theorem hat_union {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U V : IntAlg H) : hat h1H (unionA U V) = hat h1H U ∪ hat h1H V := by
  ext p; simp [hat, p.2.2.2.1 U V]
theorem hat_inter {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U V : IntAlg H) : hat h1H (interA h1H U V) = hat h1H U ∩ hat h1H V := by
  ext p
  have h1 := p.2.2.2.2 (unionA (complA h1H U) (complA h1H V))
  have h2 := p.2.2.2.1 (complA h1H U) (complA h1H V)
  have h3 := p.2.2.2.2 U
  have h4 := p.2.2.2.2 V
  simp only [hat, interA, Set.mem_ofPred_eq, Set.mem_inter_iff]
  cases hpU : p.1 U <;> cases hpV : p.1 V <;> simp [h1, h2, h3, h4, hpU, hpV]
theorem hat_injective {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) : Function.Injective (hat h1H) := by
  intro U V hEq
  apply Subtype.ext
  ext x
  have hUsub : U.1 ⊆ Set.Ico 0 1 := ((isIntAlg_iff_exists_partition h1H U.1).mp U.2).choose_spec.1
  have hVsub : V.1 ⊆ Set.Ico 0 1 := ((isIntAlg_iff_exists_partition h1H V.1).mp V.2).choose_spec.1
  constructor
  · intro hxU
    have hmem : ev h1H x (hUsub hxU) ∈ hat h1H U := by simp [hat, ev, hxU]
    rw [hEq] at hmem
    simpa [hat, ev] using hmem
  · intro hxV
    have hmem : ev h1H x (hVsub hxV) ∈ hat h1H V := by simp [hat, ev, hxV]
    rw [← hEq] at hmem
    simpa [hat, ev] using hmem
theorem hat_biUnion {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (s : Finset (IntAlg H)) : ∃ U : IntAlg H, (⋃ V ∈ s, hat h1H V) = hat h1H U := by
  induction s using Finset.induction_on with
  | empty => exact ⟨botA H, by ext p; simp [hat, p.2.1]⟩
  | insert a s _ ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨unionA a U, ?_⟩
    rw [hat_union h1H, ← hU]
    ext p; simp
theorem hat_biInter {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (s : Finset (IntAlg H)) : ∃ U : IntAlg H, (⋂ V ∈ s, hat h1H V) = hat h1H U := by
  induction s using Finset.induction_on with
  | empty => exact ⟨topA h1H, by ext p; simp [hat, p.2.2.1]⟩
  | insert a s _ ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨interA h1H a U, ?_⟩
    rw [hat_inter h1H, ← hU]
    ext p; simp
theorem hat_base {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (E : Set (StoneSpace h1H)) (hE : IsOpen E) (p : StoneSpace h1H) (hpE : p ∈ E) : ∃ U : IntAlg H, p ∈ hat h1H U ∧ hat h1H U ⊆ E := by
  rw [isOpen_induced_iff] at hE
  rcases hE with ⟨W, hWopen, rfl⟩
  have hWnhds : W ∈ 𝓝 p.1 := hWopen.mem_nhds hpE
  rw [nhds_pi, Filter.mem_pi'] at hWnhds
  rcases hWnhds with ⟨I, t, ht, hsub⟩
  let pick (U : IntAlg H) : IntAlg H := if p.1 U = true then U else complA h1H U
  obtain ⟨V, hV⟩ := hat_biInter h1H (I.image pick)
  refine ⟨V, ?_, ?_⟩
  · rw [← hV]; simp only [Set.mem_iInter, Finset.mem_image]
    rintro _ ⟨U, _, rfl⟩
    by_cases hpU : p.1 U = true
    · simp [pick, hpU, hat]
    · simp [pick, hpU, hat, p.2.2.2.2 U]
  · intro q hq
    rw [← hV] at hq
    apply hsub
    intro U hUI
    have hqU : q ∈ hat h1H (pick U) := by
      simp only [Set.mem_iInter, Finset.mem_image] at hq
      exact hq (pick U) ⟨U, hUI, rfl⟩
    have heq : q.1 U = p.1 U := by
      by_cases hpU : p.1 U = true
      · simp [pick, hpU, hat] at hqU; exact hqU.trans hpU.symm
      · have hpF : p.1 U = false := Bool.eq_false_iff.mpr hpU
        simp [pick, hpU, hat, q.2.2.2.2 U] at hqU
        exact hqU.trans hpF.symm
    rw [heq]
    exact mem_of_mem_nhds (ht U)
instance instCompactStoneSpace {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) : CompactSpace (StoneSpace h1H) :=
  isCompact_iff_compactSpace.mp (isClosed_stoneSet h1H).isCompact
theorem clopen_eq_hat {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (E : Set (StoneSpace h1H)) (hE : IsClopen E) : ∃! U : IntAlg H, hat h1H U = E := by
  have hcov : ∀ p ∈ E, ∃ U : IntAlg H, p ∈ hat h1H U ∧ hat h1H U ⊆ E := hat_base h1H E hE.isOpen
  have hEcomp : IsCompact E := hE.isClosed.isCompact
  obtain ⟨s, hs⟩ := hEcomp.elim_finite_subcover
    (fun (x : E) => hat h1H (Classical.choose (hcov x.1 x.2)))
    (fun x => (isClopen_hat h1H _).isOpen)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (Classical.choose_spec (hcov p hp)).1⟩)
  let s' : Finset (IntAlg H) := s.image fun x => Classical.choose (hcov x.1 x.2)
  obtain ⟨U, hU⟩ := hat_biUnion h1H s'
  have hUE : hat h1H U = E := by
    apply Set.Subset.antisymm
    · rw [← hU]
      rintro p hp
      simp only [s', Set.mem_iUnion, Finset.mem_image] at hp
      rcases hp with ⟨_, ⟨x, _, rfl⟩, hpx⟩
      exact (Classical.choose_spec (hcov x.1 x.2)).2 hpx
    · intro p hp
      have h1 := hs hp
      rw [← hU]
      simp only [s', Set.mem_iUnion, Finset.mem_image] at h1 ⊢
      rcases h1 with ⟨x, hxs, hpx⟩
      exact ⟨_, ⟨x, hxs, rfl⟩, hpx⟩
  exact ⟨U, hUE, fun V hV => hat_injective h1H (hV.trans hUE.symm)⟩
-- 4. `P` is a Cantor space!
theorem isCantor_stoneSpace {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) [Countable H]
    (hdense : ∀ a b : ℝ, a < b → ∃ c : H, a < c.1 ∧ c.1 < b) : IsCantor (StoneSpace h1H) := by
  have : Countable (IntAlg H) := countable_intAlg
  refine
    { nonempty := ⟨ev h1H 0 ⟨le_rfl, zero_lt_one⟩⟩
      compact := instCompactStoneSpace h1H
      metrizable := TopologicalSpace.metrizableSpace_of_t3_secondCountable (StoneSpace h1H)
      clopenBasis := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun _ h => h.isOpen)
        (fun p E hpE hEopen =>
          let ⟨U, hpU, hUE⟩ := hat_base h1H E hEopen p hpE
          ⟨hat h1H U, isClopen_hat h1H U, hpU, hUE⟩)
      noIsolated := fun p hopen => ?_ }
  obtain ⟨U, hpU, hUE⟩ := hat_base h1H {p} hopen p rfl
  have hUne : U.1.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUbot : U = (botA H) := Subtype.ext hemp
    rw [hUbot] at hpU; simp [hat, p.2.1] at hpU
  obtain ⟨P0, hP0⟩ := (isIntAlg_iff_exists_partition h1H U.1).mp U.2
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨j, hj, _⟩ := P0.existsUnique_seg (hP0.1 hx₀U)
  have hseg_sub : P0.seg j ⊆ U.1 :=
    (hP0.2 j).resolve_right fun hdisj => Set.disjoint_left.mp hdisj hj hx₀U
  have hlt := P0.seg_left_lt_right j
  let a := P0.pts[j.1]'(by have := j.2; omega)
  let b := P0.pts[j.1 + 1]'(by have := j.2; omega)
  let mid := (a + b) / 2
  have ha_mem : a ∈ U.1 := hseg_sub ⟨le_rfl, hlt⟩
  have hm_mem : mid ∈ U.1 := hseg_sub ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have ha01 : a ∈ Set.Ico 0 1 := hP0.1 ha_mem
  have hm01 : mid ∈ Set.Ico 0 1 := hP0.1 hm_mem
  obtain ⟨c, hac, hcm⟩ := hdense a mid (by dsimp [mid]; linarith)
  have hev_ne : ev h1H a ha01 ≠ ev h1H mid hm01 := fun heq => by
    let W : IntAlg H := ⟨Set.Ico a c.1, ⟨[(a, c.1)], fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨P0.mem_H _ (List.getElem_mem _), c.2, ha01.1, hac.le, (hcm.trans hm01.2).le⟩,
      by ext y; simp⟩⟩
    have h1 := congrArg (fun q : StoneSpace h1H => q.1 W) heq
    simp [ev, W, hac, not_lt.mpr hcm.le] at h1
  have h1 : ev h1H a ha01 = p := hUE (by simp [hat, ev, ha_mem])
  have h2 : ev h1H mid hm01 = p := hUE (by simp [hat, ev, hm_mem])
  exact hev_ne (h1.trans h2.symm)
-- 5. Filling clopen charge `μ : ClopenCharge P Γ` of total `total`!
def stoneCharge {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ) : ClopenCharge (StoneSpace h1H) Γ :=
  { val := fun E => algCharge h1H π (Classical.choose (clopen_eq_hat h1H E.1 E.2))
    empty := by
      have hch : Classical.choose (clopen_eq_hat h1H ∅ isClopen_empty) = (botA H) :=
        hat_injective h1H ((Classical.choose_spec (clopen_eq_hat h1H ∅ isClopen_empty)).1.trans (by ext p; simp [hat, p.2.1]))
      rw [hch, algCharge_bot h1H π]
    add_disjoint := fun E₁ E₂ hdisj => by
      let U₁ := Classical.choose (clopen_eq_hat h1H E₁.1 E₁.2)
      let U₂ := Classical.choose (clopen_eq_hat h1H E₂.1 E₂.2)
      have hU₁ : hat h1H U₁ = E₁.1 := (Classical.choose_spec (clopen_eq_hat h1H E₁.1 E₁.2)).1
      have hU₂ : hat h1H U₂ = E₂.1 := (Classical.choose_spec (clopen_eq_hat h1H E₂.1 E₂.2)).1
      have hUdisj : Disjoint U₁.1 U₂.1 := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        have hx01 : x ∈ Set.Ico 0 1 := ((isIntAlg_iff_exists_partition h1H U₁.1).mp U₁.2).choose_spec.1 hx1
        have hp1 : ev h1H x hx01 ∈ E₁.1 := hU₁ ▸ (by simp [hat, ev, hx1])
        have hp2 : ev h1H x hx01 ∈ E₂.1 := hU₂ ▸ (by simp [hat, ev, hx2])
        exact Set.disjoint_left.mp hdisj hp1 hp2
      have hch : Classical.choose (clopen_eq_hat h1H (E₁.1 ∪ E₂.1) (E₁.2.union E₂.2)) = unionA U₁ U₂ :=
        hat_injective h1H ((Classical.choose_spec (clopen_eq_hat h1H (E₁.1 ∪ E₂.1) (E₁.2.union E₂.2))).1.trans
          (by rw [hat_union h1H, hU₁, hU₂]))
      rw [hch, algCharge_add h1H π U₁ U₂ hUdisj] }
theorem stoneCharge_hat {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ)
    (U : IntAlg H) : (stoneCharge h1H π).val ⟨hat h1H U, isClopen_hat h1H U⟩ = algCharge h1H π U := by
  have hch : Classical.choose (clopen_eq_hat h1H (hat h1H U) (isClopen_hat h1H U)) = U :=
    hat_injective h1H (Classical.choose_spec (clopen_eq_hat h1H (hat h1H U) (isClopen_hat h1H U))).1
  exact congrArg (algCharge h1H π) hch
theorem stoneCharge_total {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ) :
    (stoneCharge h1H π).total = π ⟨1, h1H⟩ := by
  have huniv : hat h1H (topA h1H) = Set.univ := by ext p; simp [hat, p.2.2.1]
  rw [ClopenCharge.total, (stoneCharge h1H π).val_eq_of_eq isClopen_univ (isClopen_hat h1H (topA h1H)) huniv.symm,
      stoneCharge_hat h1H π (topA h1H), algCharge_top h1H π]
theorem stoneCharge_filling {H : AddSubgroup ℝ} {Γ : Type*} [AddCommGroup Γ] (h1H : (1 : ℝ) ∈ H) (π : H →+ Γ)
    (hfiber_dense : ∀ (w : Γ) (a b : ℝ), a < b → ∃ x : H, a < x.1 ∧ x.1 < b ∧ π x = w) :
    (stoneCharge h1H π).Filling := by
  intro E hEne w
  let U := Classical.choose (clopen_eq_hat h1H E.1 E.2)
  have hUE : hat h1H U = E.1 := (Classical.choose_spec (clopen_eq_hat h1H E.1 E.2)).1
  have hUne : U.1.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUbot : U = (botA H) := Subtype.ext hemp
    obtain ⟨p, hp⟩ := hEne
    rw [← hUE, hUbot] at hp; simp [hat, p.2.1] at hp
  obtain ⟨P0, hP0⟩ := (isIntAlg_iff_exists_partition h1H U.1).mp U.2
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨j, hj, _⟩ := P0.existsUnique_seg (hP0.1 hx₀U)
  have hseg_sub : P0.seg j ⊆ U.1 := (hP0.2 j).resolve_right fun hdisj => Set.disjoint_left.mp hdisj hj hx₀U
  have hlt := P0.seg_left_lt_right j
  let a := P0.pts[j.1]'(by have := j.2; omega)
  let b := P0.pts[j.1 + 1]'(by have := j.2; omega)
  have haH : a ∈ H := P0.mem_H _ (List.getElem_mem _)
  have ha01 : a ∈ Set.Ico 0 1 := hP0.1 (hseg_sub ⟨le_rfl, hlt⟩)
  have hb1 : b ≤ 1 := (P0.mem_Icc_of_mem (List.getElem_mem _)).2
  obtain ⟨δ, hδ0, hδlt, hπδ⟩ := hfiber_dense w 0 (b - a) (sub_pos.mpr hlt)
  let V : IntAlg H := ⟨Set.Ico a (a + δ.1), ⟨[(a, a + δ.1)], fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨haH, H.add_mem haH δ.2, ha01.1, by linarith, by linarith⟩, by ext y; simp⟩⟩
  have hVU : V.1 ⊆ U.1 := fun y hy => hseg_sub ⟨hy.1, by linarith [hy.2]⟩
  refine ⟨⟨hat h1H V, isClopen_hat h1H V⟩, ⟨ev h1H a ha01, by simp [hat, ev, V, hδ0]⟩, ?_, ?_⟩
  · rw [← hUE]
    refine ⟨fun p hp => ?_, fun hsub => ?_⟩
    · have hEq : unionA V U = U := Subtype.ext (Set.union_eq_right.mpr hVU)
      have := p.2.2.2.1 V U
      rw [hEq] at this
      simp only [hat, Set.mem_ofPred_eq] at hp ⊢
      rw [this, hp]; rfl
    · have had_mem : a + δ.1 ∈ U.1 := hseg_sub ⟨by linarith, by linarith⟩
      have had01 : a + δ.1 ∈ Set.Ico 0 1 := hP0.1 had_mem
      have hpU : ev h1H (a + δ.1) had01 ∈ hat h1H U := by simp [hat, ev, had_mem]
      have hpV := hsub hpU
      simp [hat, ev, V] at hpV
  · rw [stoneCharge_hat h1H π V, algCharge_Ico h1H π haH (H.add_mem haH δ.2) ha01.1 (by linarith) (by linarith) V.2]
    have hsub_eq : (⟨(a + δ.1) - a, H.sub_mem (H.add_mem haH δ.2) haH⟩ : H) = δ := by ext; simp
    rw [hsub_eq, hπδ]
-- 6. Minimal charge-preserving homeomorphism `L : P ≃ₜ P` induced by `rot α`!
def rotHomeo {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (γ : ℝ) (hγ : γ ∈ H) (p : StoneSpace h1H) : StoneSpace h1H :=
  ⟨fun U => p.1 (rotPre h1H γ hγ U), by
    refine ⟨?_, ?_, fun U V => ?_, fun U => ?_⟩
    · dsimp only
      have hEq : rotPre h1H γ hγ (botA H) = (botA H) := Subtype.ext (by ext x; simp [rotPre, botA])
      rw [hEq, p.2.1]
    · dsimp only
      have hEq : rotPre h1H γ hγ (topA h1H) = (topA h1H) := Subtype.ext (by
        ext x; simp only [rotPre, topA, Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
        intro _; exact rot_mem_Ico γ x)
      rw [hEq, p.2.2.1]
    · dsimp only
      have hEq : rotPre h1H γ hγ (unionA U V) = unionA (rotPre h1H γ hγ U) (rotPre h1H γ hγ V) :=
        Subtype.ext (by ext x; simp [rotPre, unionA]; tauto)
      rw [hEq, p.2.2.2.1]
    · dsimp only
      have hEq : rotPre h1H γ hγ (complA h1H U) = complA h1H (rotPre h1H γ hγ U) :=
        Subtype.ext (by
          ext x; simp only [rotPre, complA, Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff]
          constructor
          · rintro ⟨hx, _, hnot⟩; exact ⟨hx, fun h => hnot h.2⟩
          · rintro ⟨hx, hnot⟩; exact ⟨hx, rot_mem_Ico γ x, fun h => hnot ⟨hx, h⟩⟩)
      rw [hEq, p.2.2.2.2]⟩
theorem continuous_rotHomeo {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (γ : ℝ) (hγ : γ ∈ H) : Continuous (rotHomeo h1H γ hγ) :=
  Continuous.subtype_mk
    (continuous_pi fun U => (continuous_apply (rotPre h1H γ hγ U)).comp
      (continuous_subtypeVal : Continuous (Subtype.val : StoneSpace h1H → IntAlg H → Bool))) _
theorem rotPre_comp {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (γ₁ γ₂ : ℝ) (h1 : γ₁ ∈ H) (h2 : γ₂ ∈ H) (U : IntAlg H) :
    rotPre h1H γ₂ h2 (rotPre h1H γ₁ h1 U) = rotPre h1H (γ₁ + γ₂) (H.add_mem h1 h2) U := by
  apply Subtype.ext; ext x
  simp only [rotPre, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hx, _, hU⟩; exact ⟨hx, by rwa [rot_comp γ₁ γ₂ x] at hU⟩
  · rintro ⟨hx, hU⟩; exact ⟨hx, rot_mem_Ico γ₂ x, by rwa [rot_comp γ₁ γ₂ x]⟩
theorem rotPre_zero {H : AddSubgroup ℝ} (h1H : (1 : ℝ) ∈ H) (U : IntAlg H) : rotPre h1H 0 H.zero_mem U = U := by
  apply Subtype.ext; ext x
  have hUsub : U.1 ⊆ Set.Ico 0 1 := ((isIntAlg_iff_exists_partition h1H U.1).mp U.2).choose_spec.1
  simp only [rotPre, Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨fun ⟨hx, h⟩ => by rwa [rot_zero hx] at h, fun hx => ⟨hUsub hx, by rwa [rot_zero (hUsub hx)]⟩⟩

end MinimalCenter
end Paper3
