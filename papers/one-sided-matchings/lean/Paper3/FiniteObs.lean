import Paper3.LoadTrim
import Paper3.CyclicLift

/-!
# Paper 3, §3.3 (Lemma 5): Finite observations transfer locally constant loads to finite cycles

Proves `transfer_observations`, `lemma5_general` (for all sufficiently large multiples `N` of `d`,
transferring arbitrary visible-star and load-vector predicates simultaneously at every vertex),
and `lemma5_finite_observations` (lower/upper star-bound specialization).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BlockTreeSpec

variable {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)

/-! ### Lemma 5 (§3.3): finite observations transfer locally constant loads to a finite cycle -/

/-- Each visible star and its simultaneous load vector transfer together. -/
theorem transfer_observations
    (ℓ : TreeSpec.FullTree spec.kTreeSpec → spec.Col → ℕ)
    (hvalid : spec.kTreeSpec.toColorGraph.ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → d ∣ N →
      ∃ ℓ' : TreeSpec.FullTree (spec.cyclicTreeSpec N) → spec.Col → ℕ,
        (spec.cyclicTreeSpec N).toColorGraph.ValidLoad ℓ' ∧
        IsLocallyConstant ℓ' ∧
        ∀ y, ∃ x : TreeSpec.FullTree spec.kTreeSpec,
          spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil) =
            spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 RWord.nil) ∧
          ℓ x = ℓ' y := by
  -- For each `x : FullTree spec.kTreeSpec`, extract a finite cylinder neighborhood inside `ℓ ⁻¹' {ℓ x}`.
  have hnbhd : ∀ x : TreeSpec.FullTree spec.kTreeSpec,
      ∃ (r M J : ℕ) (U : RWord spec.Col → Set (KMark d)),
        (∀ w, IsClopen (U w)) ∧
        (∀ w, (x.1.1 w).2.2.1.2 ∈ U w) ∧
        ∀ y : TreeSpec.FullTree spec.kTreeSpec,
          (∀ w, w.1.length ≤ r →
            (y.1.1 w).1 = (x.1.1 w).1 ∧
            (y.1.1 w).2.1 = (x.1.1 w).2.1 ∧
            (y.1.1 w).2.2.1.1 = (x.1.1 w).2.2.1.1 ∧
            (y.1.1 w).2.2.1.2 ∈ U w ∧
            (y.1.1 w).2.2.2 = (x.1.1 w).2.2.2 ∧
            (∀ m < M, y.1.2.1 w m = x.1.2.1 w m) ∧
            (∀ j < J, y.1.2.2 w j = x.1.2.2 w j)) →
          ℓ y = ℓ x := by
    intro x
    have hopen : IsOpen (ℓ ⁻¹' {ℓ x}) := (hlc.isClopen_fiber (ℓ x)).isOpen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨W, hWopen, hWeq⟩ := hopen
    have hxW : x.1 ∈ W := by
      have : x ∈ Subtype.val ⁻¹' W := by rw [hWeq]; exact Set.mem_singleton _
      exact this
    have hWmem : W ∈ nhds x.1 := hWopen.mem_nhds hxW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hWmem
    obtain ⟨W1, hW1, W23, hW23, hW123⟩ := hWmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW23
    obtain ⟨W2, hW2, W3, hW3, hW23sub⟩ := hW23
    rw [nhds_pi, Filter.mem_pi] at hW1 hW2 hW3
    obtain ⟨S1, hS1fin, t1, ht1, hS1sub⟩ := hW1
    obtain ⟨S2, hS2fin, t2, ht2, hS2sub⟩ := hW2
    obtain ⟨S3, hS3fin, t3, ht3, hS3sub⟩ := hW3
    -- Unpack `t1 w` in `Bool × VType × (Vis × KMark d) × Bool` using `KMark.isTopologicalBasis_clopen`.
    have ht1_cl : ∀ w : RWord spec.Col, ∃ U : Set (KMark d),
        IsClopen U ∧ (x.1.1 w).2.2.1.2 ∈ U ∧
        ∀ p : Bool × spec.VType × (spec.Vis × KMark d) × Bool,
          p.1 = (x.1.1 w).1 → p.2.1 = (x.1.1 w).2.1 → p.2.2.1.1 = (x.1.1 w).2.2.1.1 →
          p.2.2.1.2 ∈ U → p.2.2.2 = (x.1.1 w).2.2.2 → p ∈ t1 w := by
      intro w
      have htw := ht1 w
      rw [nhds_prod_eq, Filter.mem_prod_iff] at htw
      obtain ⟨A1, hA1, B1, hB1, hAB1⟩ := htw
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hB1
      obtain ⟨A2, hA2, B2, hB2, hAB2⟩ := hB1
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hB2
      obtain ⟨A3, hA3, A4, hA4, hAB3⟩ := hB2
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hA3
      obtain ⟨A3a, hA3a, A3b, hA3b, hAB3a⟩ := hA3
      obtain ⟨U, hUcl, hxU, hUA3b⟩ :=
        (KMark.isTopologicalBasis_clopen (d := d)).mem_nhds_iff.mp hA3b
      refine ⟨U, hUcl, hxU, fun p hp1 hp2 hp3a hp3b hp4 => ?_⟩
      apply hAB1
      refine ⟨hp1.symm ▸ mem_of_mem_nhds hA1, hAB2 ⟨hp2.symm ▸ mem_of_mem_nhds hA2, ?_⟩⟩
      exact hAB3 ⟨hAB3a ⟨hp3a.symm ▸ mem_of_mem_nhds hA3a, hUA3b hp3b⟩,
                  hp4.symm ▸ mem_of_mem_nhds hA4⟩
    choose U hUcl hxU hUsub using ht1_cl
    -- Unpack `t2 w` in `ℕ → Bool` and `t3 w` in `(j : ℕ) → Fin _`.
    have ht2_fin : ∀ w : RWord spec.Col, ∃ M : ℕ,
        ∀ f : ℕ → Bool, (∀ m < M, f m = x.1.2.1 w m) → f ∈ t2 w := fun w => by
      have htw := ht2 w
      rw [nhds_pi, Filter.mem_pi] at htw
      obtain ⟨Bm, hBmfin, tm, htm, hBmsub⟩ := htw
      let M : ℕ := hBmfin.toFinset.sup (fun m => m + 1)
      refine ⟨M, fun f hf => hBmsub fun m hm => ?_⟩
      have hmlt : m < M := by
        have hle : m + 1 ≤ M := Finset.le_sup (f := fun n => n + 1) (hBmfin.mem_toFinset.mpr hm)
        omega
      rw [hf m hmlt]
      exact mem_of_mem_nhds (htm m)
    choose Mw hMw using ht2_fin
    have ht3_fin : ∀ w : RWord spec.Col, ∃ J : ℕ,
        ∀ f : (j : ℕ) → Fin (RWord.paletteSize d (j + 1)),
          (∀ j < J, f j = x.1.2.2 w j) → f ∈ t3 w := fun w => by
      have htw := ht3 w
      rw [nhds_pi, Filter.mem_pi] at htw
      obtain ⟨Bj, hBjfin, tj, htj, hBjsub⟩ := htw
      let J : ℕ := hBjfin.toFinset.sup (fun j => j + 1)
      refine ⟨J, fun f hf => hBjsub fun j hj => ?_⟩
      have hjlt : j < J := by
        have hle : j + 1 ≤ J := Finset.le_sup (f := fun n => n + 1) (hBjfin.mem_toFinset.mpr hj)
        omega
      rw [hf j hjlt]
      exact mem_of_mem_nhds (htj j)
    choose Jw hJw using ht3_fin
    let S : Finset (RWord spec.Col) := hS1fin.toFinset ∪ hS2fin.toFinset ∪ hS3fin.toFinset
    let r : ℕ := S.sup fun w => w.1.length
    let M : ℕ := hS2fin.toFinset.sup Mw
    let J : ℕ := hS3fin.toFinset.sup Jw
    refine ⟨r, M, J, U, hUcl, hxU, fun y hy => ?_⟩
    have hy1 : y.1.1 ∈ W1 := hS1sub fun w hw => by
      have hwS : w ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (hS1fin.mem_toFinset.mpr hw))
      have hle : w.1.length ≤ r := Finset.le_sup (f := fun u : RWord spec.Col => u.1.length) hwS
      have h := hy w hle
      exact hUsub w (y.1.1 w) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    have hy2 : y.1.2.1 ∈ W2 := hS2sub fun w hw => by
      have hw2 : w ∈ hS2fin.toFinset := hS2fin.mem_toFinset.mpr hw
      have hwS : w ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ hw2)
      have hle : w.1.length ≤ r := Finset.le_sup (f := fun u : RWord spec.Col => u.1.length) hwS
      have hMle : Mw w ≤ M := Finset.le_sup (f := Mw) hw2
      exact hMw w (y.1.2.1 w) fun m hm => (hy w hle).2.2.2.2.2.1 m (lt_of_lt_of_le hm hMle)
    have hy3 : y.1.2.2 ∈ W3 := hS3sub fun w hw => by
      have hw3 : w ∈ hS3fin.toFinset := hS3fin.mem_toFinset.mpr hw
      have hwS : w ∈ S := Finset.mem_union_right _ hw3
      have hle : w.1.length ≤ r := Finset.le_sup (f := fun u : RWord spec.Col => u.1.length) hwS
      have hJle : Jw w ≤ J := Finset.le_sup (f := Jw) hw3
      exact hJw w (y.1.2.2 w) fun j hj => (hy w hle).2.2.2.2.2.2 j (lt_of_lt_of_le hj hJle)
    have hyW : y.1 ∈ W := hW123 ⟨hy1, hW23sub ⟨hy2, hy3⟩⟩
    have hy_mem : y ∈ ℓ ⁻¹' {ℓ x} := by rw [← hWeq]; exact hyW
    exact hy_mem
  choose rx Mx Jx Ux hUx_cl hUx_mem hUx_const using hnbhd
  -- Open cover of compact `FullTree spec.kTreeSpec` → finite subcover.
  let cell (x : TreeSpec.FullTree spec.kTreeSpec) : Set (TreeSpec.FullTree spec.kTreeSpec) :=
    {y | ∀ w ∈ RWord.ballFinset (rx x),
      (y.1.1 w).1 = (x.1.1 w).1 ∧
      (y.1.1 w).2.1 = (x.1.1 w).2.1 ∧
      (y.1.1 w).2.2.1.1 = (x.1.1 w).2.2.1.1 ∧
      (y.1.1 w).2.2.1.2 ∈ Ux x w ∧
      (y.1.1 w).2.2.2 = (x.1.1 w).2.2.2 ∧
      (∀ m ∈ Finset.range (Mx x), y.1.2.1 w m = x.1.2.1 w m) ∧
      (∀ j ∈ Finset.range (Jx x), y.1.2.2 w j = x.1.2.2 w j)}
  have hcell_open : ∀ x, IsOpen (cell x) := fun x => by
    have hEq : cell x = ⋂ w ∈ RWord.ballFinset (rx x),
        ({y | (y.1.1 w).1 = (x.1.1 w).1} ∩
         {y | (y.1.1 w).2.1 = (x.1.1 w).2.1} ∩
         {y | (y.1.1 w).2.2.1.1 = (x.1.1 w).2.2.1.1} ∩
         {y | (y.1.1 w).2.2.1.2 ∈ Ux x w} ∩
         {y | (y.1.1 w).2.2.2 = (x.1.1 w).2.2.2} ∩
         (⋂ m ∈ Finset.range (Mx x), {y | y.1.2.1 w m = x.1.2.1 w m}) ∩
         (⋂ j ∈ Finset.range (Jx x), {y | y.1.2.2 w j = x.1.2.2 w j})) := by
      ext y; simp [cell, and_assoc]
    rw [hEq]
    refine isOpen_biInter_finset fun w _ => ?_
    have hc1 : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => (y.1.1 w).1) :=
      continuous_fst.comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))
    have hc2 : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => (y.1.1 w).2.1) :=
      (continuous_fst.comp continuous_snd).comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))
    have hc3a : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => (y.1.1 w).2.2.1.1) :=
      continuous_fst.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
        ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal)))
    have hc3b : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => (y.1.1 w).2.2.1.2) :=
      continuous_snd.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
        ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal)))
    have hc4 : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => (y.1.1 w).2.2.2) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp
        ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))
    refine (((((((isOpen_discrete ({(x.1.1 w).1} : Set Bool)).preimage hc1).inter
      ((isOpen_discrete ({(x.1.1 w).2.1} : Set spec.VType)).preimage hc2)).inter
      ((isOpen_discrete ({(x.1.1 w).2.2.1.1} : Set spec.Vis)).preimage hc3a)).inter
      ((hUx_cl x w).isOpen.preimage hc3b)).inter
      ((isOpen_discrete ({(x.1.1 w).2.2.2} : Set Bool)).preimage hc4)).inter
      (isOpen_biInter_finset fun m _ => ?_)).inter (isOpen_biInter_finset fun j _ => ?_)
    · have hcm : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => y.1.2.1 w m) :=
        (continuous_apply m).comp ((continuous_apply w).comp
          ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal))
      exact (isOpen_discrete ({x.1.2.1 w m} : Set Bool)).preimage hcm
    · have hcj : Continuous (fun y : TreeSpec.FullTree spec.kTreeSpec => y.1.2.2 w j) :=
        (continuous_apply j).comp ((continuous_apply w).comp
          ((continuous_snd.comp continuous_snd).comp continuous_subtypeVal))
      exact (isOpen_discrete ({x.1.2.2 w j} : Set (Fin (RWord.paletteSize d (j + 1))))).preimage hcj
  have hcov : (Set.univ : Set (TreeSpec.FullTree spec.kTreeSpec)) ⊆ ⋃ x, cell x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, fun w _ => ⟨rfl, rfl, rfl, hUx_mem x w, rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hcomp : IsCompact (Set.univ : Set (TreeSpec.FullTree spec.kTreeSpec)) :=
    (TreeSpec.instCompactFullTree spec.kTreeSpec).isCompact_univ
  obtain ⟨Fcov, hFcov⟩ := hcomp.elim_finite_subcover cell hcell_open hcov
  -- Common radius `r`, bit bound `M`, distance bound `J`, and finite clopen partition `part` of `KMark d`.
  let r : ℕ := max 1 (Fcov.sup rx)
  let M : ℕ := Fcov.sup Mx
  let J : ℕ := Fcov.sup Jx
  let clopens : Finset (TreeSpec.FullTree spec.kTreeSpec × RWord spec.Col) :=
    Fcov ×ˢ RWord.ballFinset r
  let part (v : KMark d) : clopens → Bool := fun p => decide (v ∈ Ux p.1.1 p.1.2)
  have hpart_lc : IsLocallyConstant part := by
    apply locallyConstant_pi
    intro p
    have h1 := locallyConstant_if (hUx_cl p.1.1 p.1.2) (.const true) (.const false)
    convert h1 using 1
    funext v
    by_cases hv : v ∈ Ux p.1.1 p.1.2 <;> simp [part, hv]
  -- Extract common tail cutoff `b` for `part` on all `d` limit points.
  have htail_lim : ∀ j : Fin d, ∃ bj : ℕ, ∀ z : ℤ,
      tailLabel d z = j → (bj : ℤ) < |z| → part (KMark.pt z) = part (KMark.lim j) := fun j => by
    have hopen : IsOpen (part ⁻¹' {part (KMark.lim j)}) := (hpart_lc.isClopen_fiber _).isOpen
    obtain ⟨bj, hbj⟩ := hopen j rfl
    exact ⟨bj, fun z hl hgt => hbj (Or.inr ⟨z, rfl, hl, hgt⟩)⟩
  choose bLim hbLim using htail_lim
  let b : ℕ := Finset.univ.sup bLim
  have htail : ∀ z : ℤ, (b : ℤ) < |z| → part (KMark.pt z) = part (KMark.lim (tailLabel d z)) := by
    intro z hgt
    have hle : bLim (tailLabel d z) ≤ b := Finset.le_sup (Finset.mem_univ _)
    exact hbLim (tailLabel d z) z rfl (by omega)
  let R : ℕ := r + 1
  refine ⟨b + (R + 1) * (d - 1), ?_⟩
  intro N hNbig hNdvd
  -- Observation map `obsK` and `obsC` into a common finite type `Obs`.
  let Obs := (w : RWord.ballFinset (Col := spec.Col) r) →
    Bool × spec.VType × spec.Vis × (clopens → Bool) × Bool ×
      (Fin M → Bool) × ((j : Fin J) → Fin (RWord.paletteSize d (j.1 + 1)))
  let obsK (x : TreeSpec.FullTree spec.kTreeSpec) : Obs := fun w =>
    ((x.1.1 w.1).1, (x.1.1 w.1).2.1, (x.1.1 w.1).2.2.1.1, part (x.1.1 w.1).2.2.1.2,
     (x.1.1 w.1).2.2.2, fun m => x.1.2.1 w.1 m.1, fun j => x.1.2.2 w.1 j.1)
  let obsC (y : TreeSpec.FullTree (spec.cyclicTreeSpec N)) : Obs := fun w =>
    ((y.1.1 w.1).1, (y.1.1 w.1).2.1, (y.1.1 w.1).2.2.1.1,
     part (KMark.pt (toSymInt N (y.1.1 w.1).2.2.1.2)),
     (y.1.1 w.1).2.2.2, fun m => y.1.2.1 w.1 m.1, fun j => y.1.2.2 w.1 j.1)
  -- `obsK` uniquely determines `ℓ`.
  have hobsK_det : ∀ x₁ x₂ : TreeSpec.FullTree spec.kTreeSpec, obsK x₁ = obsK x₂ → ℓ x₁ = ℓ x₂ := by
    intro x₁ x₂ hEq
    have hx1_cov := hFcov (Set.mem_univ x₁)
    simp only [Set.mem_iUnion] at hx1_cov
    obtain ⟨x₀, hx₀F, hx1_cell⟩ := hx1_cov
    have hrx : rx x₀ ≤ r := le_trans (Finset.le_sup hx₀F) (le_max_right 1 _)
    have hMx : Mx x₀ ≤ M := Finset.le_sup hx₀F
    have hJx : Jx x₀ ≤ J := Finset.le_sup hx₀F
    have h1 : ℓ x₁ = ℓ x₀ := hUx_const x₀ x₁ fun w hw => by
      have h := hx1_cell w (RWord.mem_ballFinset hw)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        fun m hm => h.2.2.2.2.2.1 m (Finset.mem_range.mpr hm),
        fun j hj => h.2.2.2.2.2.2 j (Finset.mem_range.mpr hj)⟩
    have h2 : ℓ x₂ = ℓ x₀ := hUx_const x₀ x₂ fun w hw => by
      have hwR : w ∈ RWord.ballFinset r := RWord.mem_ballFinset (le_trans hw hrx)
      have h := hx1_cell w (RWord.mem_ballFinset hw)
      have hobs := congrFun hEq ⟨w, hwR⟩
      simp only [obsK, Prod.mk.injEq] at hobs
      have hp_mem : (x₀, w) ∈ clopens := Finset.mem_product.mpr ⟨hx₀F, hwR⟩
      have hpart_eq := congrFun hobs.2.2.2.1 ⟨(x₀, w), hp_mem⟩
      simp only [part, decide_eq_decide] at hpart_eq
      refine ⟨hobs.1.symm.trans h.1, hobs.2.1.symm.trans h.2.1, hobs.2.2.1.symm.trans h.2.2.1,
        hpart_eq.mp h.2.2.2.1, hobs.2.2.2.2.1.symm.trans h.2.2.2.2.1, ?_, ?_⟩
      · intro m hm
        have hm' : m < M := lt_of_lt_of_le hm hMx
        exact (congrFun hobs.2.2.2.2.2.1 ⟨m, hm'⟩).symm.trans
          (h.2.2.2.2.2.1 m (Finset.mem_range.mpr hm))
      · intro j hj
        have hj' : j < J := lt_of_lt_of_le hj hJx
        exact (congrFun hobs.2.2.2.2.2.2 ⟨j, hj'⟩).symm.trans
          (h.2.2.2.2.2.2 j (Finset.mem_range.mpr hj))
    exact h1.trans h2.symm
  -- Every cyclic tree `y` lifts to `x` matching `obsC y` AND matching `obsC (fullTurn c y)` for every active `c`.
  have hlift_ball : ∀ y : TreeSpec.FullTree (spec.cyclicTreeSpec N),
      ∃ x : TreeSpec.FullTree spec.kTreeSpec,
        obsK x = obsC y ∧
        spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil) =
          spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 RWord.nil) ∧
        (∀ c, (x.1.1 (RWord.single c)).1 = (y.1.1 (RWord.single c)).1) ∧
        (∀ c, (y.1.1 (RWord.single c)).1 = true →
          obsK (spec.kTreeSpec.fullTurn c x) = obsC ((spec.cyclicTreeSpec N).fullTurn c y)) := by
    intro y
    obtain ⟨x, hx⟩ := spec.exists_lift_of_cyclic part b htail hNdvd hNbig y
    have hlen_ball : ∀ w : RWord.ballFinset (Col := spec.Col) r, w.1.1.length ≤ r := by
      intro w
      have hlen : ∀ (m : ℕ) (l : List spec.Col), l ∈ RWord.listsUpTo m → l.length ≤ m := by
        intro m
        induction m with
        | zero => intro l hl; simp [RWord.listsUpTo] at hl; subst hl; simp
        | succ m ihm =>
          intro l hl
          simp only [RWord.listsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_univ, true_and] at hl
          rcases hl with hl | ⟨l', hl', c, rfl⟩
          · exact Nat.le_succ_of_le (ihm l hl)
          · simp only [List.length_cons]; exact Nat.succ_le_succ (ihm l' hl')
      have hw := w.2
      simp only [RWord.ballFinset, Finset.mem_filterMap] at hw
      obtain ⟨p, _, hp⟩ := hw
      by_cases hch : p.1.IsChain (· ≠ ·)
      · simp only [hch, ↓reduceDIte, Option.some.injEq] at hp
        rw [← hp]; exact hlen r p.1 p.2
      · simp [hch] at hp
    have hobs_self : obsK x = obsC y := by
      funext w
      have h := hx w.1 (le_trans (hlen_ball w) (Nat.le_succ r))
      simp only [obsK, obsC, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    have hact_eq : ∀ c, (x.1.1 (RWord.single c)).1 = (y.1.1 (RWord.single c)).1 := fun c =>
      (hx (RWord.single c) (by simp [RWord.single, R])).1
    have hproj_eq : spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil) =
        spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 RWord.nil) := by
      refine Prod.ext (hx RWord.nil (Nat.zero_le R)).2.1 (funext fun c => ?_)
      simp only [projStar, TreeSpec.bareStarAt, RWord.neighbor_nil]
      have h1 := hx (RWord.single c) (by simp [RWord.single, R])
      have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
        unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
      rw [hew]
      by_cases hc : (y.1.1 (RWord.single c)).1 = true
      · have hcx : (x.1.1 (RWord.single c)).1 = true := h1.1.trans hc
        simp [hc, hcx, h1.2.1, h1.2.2.1]
      · have hcx : ¬ (x.1.1 (RWord.single c)).1 = true := by rw [h1.1]; exact hc
        simp [hc, hcx]
    refine ⟨x, hobs_self, hproj_eq, hact_eq, fun c hc => ?_⟩
    have hcx : (x.1.1 (RWord.single c)).1 = true := (hact_eq c).trans hc
    funext w
    have hstep_le : (w.1.step c).1.length ≤ R := by
      have hwle := hlen_ball w
      have h1 : (w.1.step c).1.length ≤ w.1.1.length + 1 := by
        simp only [RWord.step]
        cases w.1.1 with
        | nil => simp [RWord.stepList]
        | cons a rest => simp only [RWord.stepList]; split_ifs <;> simp; omega
      omega
    have hstep := hx (w.1.step c) hstep_le
    have htx := spec.kTreeSpec.fullTurn_val_of_active c hcx
    have hty := (spec.cyclicTreeSpec N).fullTurn_val_of_active c hc
    simp only [obsK, obsC, htx, hty, TreeSpec.fullRerootRaw, TreeSpec.bareRerootRaw,
      hstep.1, hstep.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2]
    -- Check the rerooted edge mark (`Vis` and `part`-cell).
    have hre_vis : (RWord.rerootEdge (default : spec.Vis × KMark d) c (fun u => (x.1.1 u).2.2.1) w.1).1 =
        (RWord.rerootEdge (default : spec.Vis × ZMod (2 * N + 1)) c (fun u => (y.1.1 u).2.2.1) w.1).1 ∧
        part (RWord.rerootEdge (default : spec.Vis × KMark d) c (fun u => (x.1.1 u).2.2.1) w.1).2 =
        part (KMark.pt (toSymInt N
          (RWord.rerootEdge (default : spec.Vis × ZMod (2 * N + 1)) c (fun u => (y.1.1 u).2.2.1) w.1).2)) := by
      unfold RWord.rerootEdge
      by_cases h0 : w.1 = RWord.nil
      · simp only [h0, ↓reduceIte]
        exact ⟨rfl, by change part (KMark.pt 0) = part (KMark.pt (toSymInt N 0)); rw [toSymInt_zero]⟩
      · simp only [h0, ↓reduceIte]
        by_cases h1 : w.1 = RWord.single c
        · simp only [h1, ↓reduceIte]
          have hsc := hx (RWord.single c) (by simp [RWord.single, R])
          exact ⟨hsc.2.2.1, hsc.2.2.2.1⟩
        · simp only [h1, ↓reduceIte]
          exact ⟨hstep.2.2.1, hstep.2.2.2.1⟩
    simp [hre_vis.1, hre_vis.2]
  -- `obsC` is locally constant.
  have hobsC_lc : IsLocallyConstant obsC := by
    apply locallyConstant_pi
    intro w
    have hc1 : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) => (y.1.1 w.1).1) :=
      continuous_fst.comp ((continuous_apply w.1).comp (continuous_fst.comp continuous_subtypeVal))
    have hc2 : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) => (y.1.1 w.1).2.1) :=
      (continuous_fst.comp continuous_snd).comp ((continuous_apply w.1).comp (continuous_fst.comp continuous_subtypeVal))
    have hc3a : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) => (y.1.1 w.1).2.2.1.1) :=
      continuous_fst.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
        ((continuous_apply w.1).comp (continuous_fst.comp continuous_subtypeVal)))
    have hc3b : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) => (y.1.1 w.1).2.2.1.2) :=
      continuous_snd.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp
        ((continuous_apply w.1).comp (continuous_fst.comp continuous_subtypeVal)))
    have hc4 : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) => (y.1.1 w.1).2.2.2) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp
        ((continuous_apply w.1).comp (continuous_fst.comp continuous_subtypeVal))
    have hcm : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) => fun m : Fin M => y.1.2.1 w.1 m.1) :=
      continuous_pi fun m => (continuous_apply m.1).comp ((continuous_apply w.1).comp
        ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal))
    have hcj : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) =>
        fun j : Fin J => y.1.2.2 w.1 j.1) :=
      continuous_pi fun j => (continuous_apply j.1).comp ((continuous_apply w.1).comp
        ((continuous_snd.comp continuous_snd).comp continuous_subtypeVal))
    have hlc_all : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) =>
        ((y.1.1 w.1).1, (y.1.1 w.1).2.1, (y.1.1 w.1).2.2.1.1,
         part (KMark.pt (toSymInt N (y.1.1 w.1).2.2.1.2)),
         (y.1.1 w.1).2.2.2, fun m : Fin M => y.1.2.1 w.1 m.1,
         fun j : Fin J => y.1.2.2 w.1 j.1)) := by
      have hc3b' : Continuous (fun y : TreeSpec.FullTree (spec.cyclicTreeSpec N) =>
          part (KMark.pt (toSymInt N (y.1.1 w.1).2.2.1.2))) :=
        (continuous_of_discreteTopology (f := fun z : ZMod (2 * N + 1) => part (KMark.pt (toSymInt N z)))).comp hc3b
      exact hc1.prodMk (hc2.prodMk (hc3a.prodMk (hc3b'.prodMk (hc4.prodMk (hcm.prodMk hcj)))))
    exact (IsLocallyConstant.iff_continuous _).mpr hlc_all
  let loadOfObs (o : Obs) : spec.Col → ℕ :=
    if h : ∃ x : TreeSpec.FullTree spec.kTreeSpec, obsK x = o then ℓ (Classical.choose h) else fun _ => 0
  have hloadOfObs_eq : ∀ x : TreeSpec.FullTree spec.kTreeSpec, loadOfObs (obsK x) = ℓ x := fun x => by
    have hex : ∃ x' : TreeSpec.FullTree spec.kTreeSpec, obsK x' = obsK x := ⟨x, rfl⟩
    simp only [loadOfObs, hex, ↓reduceDIte]
    exact hobsK_det _ x (Classical.choose_spec hex)
  let ℓsrc (y : TreeSpec.FullTree (spec.cyclicTreeSpec N)) : spec.Col → ℕ := loadOfObs (obsC y)
  have hℓsrc_lc : IsLocallyConstant ℓsrc := hobsC_lc.comp loadOfObs
  have hread : ∀ x : TreeSpec.FullTree spec.kTreeSpec,
      ∀ y : TreeSpec.FullTree (spec.cyclicTreeSpec N), obsK x = obsC y → ℓ x = ℓsrc y :=
    fun x _ h => (hloadOfObs_eq x).symm.trans (congrArg loadOfObs h)
  refine ⟨ℓsrc, ⟨?_, ?_⟩, hℓsrc_lc, ?_⟩
  · intro y c hc
    obtain ⟨x, hobs, _, he, _⟩ := hlift_ball y
    rw [← hread x y hobs]
    exact hvalid.off x c (fun h => hc ((he c).symm.trans h))
  · intro y c hc
    obtain ⟨x, hobs, _, he, ht⟩ := hlift_ball y
    change ℓsrc ((spec.cyclicTreeSpec N).fullTurn c y) c = ℓsrc y c
    rw [← hread x y hobs, ← hread (spec.kTreeSpec.fullTurn c x) _ (ht c hc)]
    exact hvalid.symm x c ((he c).trans hc)
  · intro y
    obtain ⟨x, hobs, hproj, _, _⟩ := hlift_ball y
    exact ⟨x, hproj, hread x y hobs⟩

/-- Lemma 5, allowing any predicate on the sum at each visible star.
In particular, both lower and upper bounds may be imposed on either side. -/
theorem lemma5_general (k : ℕ) (P : spec.VisStar → ℕ → Prop)
    (ℓ : TreeSpec.FullTree spec.kTreeSpec → spec.Col → ℕ)
    (hvalid : spec.kTreeSpec.toColorGraph.ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ) (hle : ∀ x c, ℓ x c ≤ k)
    (hP : ∀ x, P (spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil))
      (∑ c : spec.Col, ℓ x c)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → d ∣ N →
      2 * N + 1 ≡ 1 [MOD d] ∧
      ∃ ℓ' : TreeSpec.FullTree (spec.cyclicTreeSpec N) → spec.Col → ℕ,
        (spec.cyclicTreeSpec N).toColorGraph.ValidLoad ℓ' ∧
        IsLocallyConstant ℓ' ∧ (∀ y c, ℓ' y c ≤ k) ∧
        ∀ y, P (spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 RWord.nil))
          (∑ c : spec.Col, ℓ' y c) := by
  obtain ⟨N₀, h⟩ := spec.transfer_observations ℓ hvalid hlc
  refine ⟨N₀, fun N hn hd => ?_⟩
  obtain ⟨ℓ', hv, hl, hw⟩ := h N hn hd
  refine ⟨?_, ℓ', hv, hl, ?_, ?_⟩
  · have hz : 2 * N ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 2)
    simpa only [zero_add] using hz.add_right 1
  · intro y c
    obtain ⟨x, _, e⟩ := hw y
    rw [← e]
    exact hle x c
  · intro y
    obtain ⟨x, he, e⟩ := hw y
    rw [← he, ← e]
    exact hP x

/-- **Lemma 5 (finite observations, §3.3)**: Any locally constant valid load in `{0, ..., k}`
on `FullTree spec.kTreeSpec` satisfying star-only lower bounds at side `s` and upper bounds at
side `!s` transfers to a locally constant valid load in `{0, ..., k}` on
`FullTree (spec.cyclicTreeSpec N)` satisfying the exact same bounds, for some `N > 0` with
`d ∣ N` (hence `Nat.Coprime d (2 * N + 1)`). -/
theorem lemma5_finite_observations (s : Bool) (k : ℕ)
    (lo hi : spec.VisStar → ℕ)
    (ℓ : TreeSpec.FullTree spec.kTreeSpec → spec.Col → ℕ)
    (hvalid : spec.kTreeSpec.toColorGraph.ValidLoad ℓ)
    (hlc : IsLocallyConstant ℓ)
    (hle_k : ∀ x c, ℓ x c ≤ k)
    (hlo : ∀ x, spec.side (x.1.1 RWord.nil).2.1 = s →
      lo (spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil)) ≤ ∑ c : spec.Col, ℓ x c)
    (hhi : ∀ x, spec.side (x.1.1 RWord.nil).2.1 = !s →
      ∑ c : spec.Col, ℓ x c ≤ hi (spec.projStar (spec.kTreeSpec.bareStarAt x.1.1 RWord.nil))) :
    ∃ N : ℕ, 0 < N ∧ d ∣ N ∧
      ∃ ℓ' : TreeSpec.FullTree (spec.cyclicTreeSpec N) → spec.Col → ℕ,
        (spec.cyclicTreeSpec N).toColorGraph.ValidLoad ℓ' ∧
        IsLocallyConstant ℓ' ∧
        (∀ y c, ℓ' y c ≤ k) ∧
        (∀ y, spec.side (y.1.1 RWord.nil).2.1 = s →
          lo (spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 RWord.nil)) ≤ ∑ c : spec.Col, ℓ' y c) ∧
        (∀ y, spec.side (y.1.1 RWord.nil).2.1 = !s →
          ∑ c : spec.Col, ℓ' y c ≤ hi (spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 RWord.nil))) := by
  let P := fun st : spec.VisStar => fun n : ℕ =>
    (spec.side st.1 = s → lo st ≤ n) ∧ (spec.side st.1 = !s → n ≤ hi st)
  obtain ⟨b,h⟩ := spec.lemma5_general k P ℓ hvalid hlc hle_k
    (fun x => ⟨hlo x, hhi x⟩)
  let N := (b + 1) * d
  have hN : b < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self b)
    (Nat.le_mul_of_pos_right _ (NeZero.pos d))
  have hd : d ∣ N := dvd_mul_left _ _
  obtain ⟨_,ℓ',hv,hl,hk,hP⟩ := h N hN hd
  exact ⟨N,Nat.zero_lt_of_lt hN,hd,ℓ',hv,hl,hk,fun y => (hP y).1,fun y => (hP y).2⟩

end BlockTreeSpec
end Paper3
