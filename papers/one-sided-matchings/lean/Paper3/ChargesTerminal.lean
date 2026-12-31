import Paper3.ChargesOrdList
import Paper3.ClopenPartitions

/-!
# Paper 3, §6.3: Terminal missing colors, deficits, and Cantor terminal cells `Θ_i(c, z)`
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TableAlgebra

/-! ### §6.3: Terminal cells, vector space `ChargeVec g`, and initial charge on `T₀` -/

/-- Special color `c_* = d` (`d + 1` in 1-indexed manuscript notation, §6.3). -/
def cStar (d : ℕ) : Fin (d + 1) := ⟨d, by omega⟩

/-- Color `3` (`2` in 0-indexed `Fin (d + 1)`, §6.3). -/
def cThree (d : ℕ) (hd : 3 ≤ d) : Fin (d + 1) := ⟨2, by omega⟩

theorem cStar_ne_cThree {d : ℕ} (hd : 3 ≤ d) : cStar d ≠ cThree d hd := by
  simp [cStar, cThree, Fin.ext_iff]; omega

/-- Set of colors absent from a visible star `st`. -/
def missingColors {d m : ℕ} {a0 a1 g : Fin d → ℕ}
    (st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun c => (st.2 c).isRight = false

/-- Designated missing color of a terminal visible star: `cStar d` if missing, otherwise the
least missing color distinct from `cThree d hd` (§6.3). -/
def termColor (d : ℕ) (hd : 3 ≤ d) {m : ℕ} {a0 a1 g : Fin d → ℕ}
    (st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))) :
    Fin (d + 1) :=
  if cStar d ∈ missingColors st then cStar d
  else if h : (missingColors st \ {cThree d hd}).Nonempty then
    (missingColors st \ {cThree d hd}).min' h
  else cStar d

theorem termColor_spec {d m : ℕ} (hd : 3 ≤ d) {a0 a1 g : Fin d → ℕ} {i : Bool}
    {st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))}
    (hst : st ∈ partialVisStar d m a0 a1 g i) (htm : st.1.1 = 2 * m) :
    termColor d hd st ∈ missingColors st ∧ termColor d hd st ≠ cThree d hd := by
  have hact_card : (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight).card = d - 1 :=
    partialVisStar_card_term hst htm
  have hmiss_card : (missingColors st).card = 2 := by
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight) (missingColors st) := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [missingColors, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h2] at h1; cases h1
    have hun : (Finset.univ.filter fun c : Fin (d + 1) => (st.2 c).isRight) ∪ missingColors st = Finset.univ := by
      ext c; simp only [missingColors, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases (st.2 c).isRight <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hact_card] at hsum
    omega
  unfold termColor
  by_cases hcs : cStar d ∈ missingColors st
  · rw [ite_eq_left hcs]
    exact ⟨hcs, cStar_ne_cThree hd⟩
  · rw [ite_eq_right hcs]
    have hne : (missingColors st \ {cThree d hd}).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : (missingColors st).card - ({cThree d hd} : Finset (Fin (d + 1))).card ≤
          (missingColors st \ {cThree d hd}).card := Finset.le_card_sdiff _ _
      simp only [Finset.card_singleton, hmiss_card] at hsub
      omega
    rw [dite_eq_left hne]
    have hm := Finset.min'_mem (missingColors st \ {cThree d hd}) hne
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hm
    exact hm

/-- Last-block (`g`-block) deficit at a terminal visible star `st` (§6.3). -/
def termDeficit {d m : ℕ} {a0 a1 g : Fin d → ℕ}
    (st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))) :
    GBox g :=
  fun r => ⟨g r - starVisSum st (Sum.inr (Sum.inr r)), by omega⟩

/-- Every pair `(c, z)` with `c ≠ cThree d hd` and `z : GBox g` is realized by a terminal
allowed visible star (§6.3). -/
theorem exists_termStar_with {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m) {a0 a1 g : Fin d → ℕ} (i : Bool)
    {c : Fin (d + 1)} (hc : c ≠ cThree d hd) (z : GBox g) :
    ∃ st ∈ partialVisStar d m a0 a1 g i,
      st.1.1 = 2 * m ∧ termColor d hd st = c ∧ termDeficit st = z := by
  -- Active colors are all colors other than `c` and `cThree d hd` (`d - 1` colors).
  let rem : Finset (Fin (d + 1)) := Finset.univ \ {c, cThree d hd}
  have hrcard : rem.card = d - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hc]
    omega
  let Cfun : Fin d → Fin (d + 1) := fun r =>
    if hr : r.1 < d - 1 then (rem.equivFin.symm ⟨r.1, by omega⟩).1 else c
  have hCinj : Function.Injective Cfun := fun r₁ r₂ h => by
    by_cases h1 : r₁.1 < d - 1
    · by_cases h2 : r₂.1 < d - 1
      · simp only [Cfun, h1, h2, ↓reduceDIte] at h
        have h3 := rem.equivFin.symm.injective (Subtype.ext h)
        exact Fin.ext (by simpa using Fin.ext_iff.mp h3)
      · simp only [Cfun, h1, h2, ↓reduceDIte] at h
        have hm := (Finset.mem_sdiff.mp (rem.equivFin.symm ⟨r₁.1, by omega⟩).2).2
        exact (hm (by rw [h]; simp)).elim
    · by_cases h2 : r₂.1 < d - 1
      · simp only [Cfun, h1, h2, ↓reduceDIte] at h
        have hm := (Finset.mem_sdiff.mp (rem.equivFin.symm ⟨r₂.1, by omega⟩).2).2
        exact (hm (by rw [← h]; simp)).elim
      · exact Fin.ext (by have := r₁.2; have := r₂.2; omega)
  let vKeep : ThreeBox a0 a1 g :=
    mkVisBox (fun b => match b with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr r) => g r - visBoxVal z r) (fun b => by
        rcases b with r | (r | r) <;> simp [ThreeTotal, visTotal])
  let V : Fin d → ThreeBox a0 a1 g := fun r => if r = rZero hd then vKeep else visBoxZero _
  let st := mkLevelVisStar hm ⟨2 * m, by omega⟩ Cfun V (rLast hd)
  have hst_mem : st ∈ partialVisStar d m a0 a1 g i := by
    apply mkLevelVisStar_mem hm ⟨2 * m, by omega⟩ hCinj V (rLast hd)
    · intro hnt; simp at hnt
    · intro _ b
      have h0in : rZero hd ∈ Finset.univ.erase (rLast hd) :=
        Finset.mem_erase.mpr ⟨rZero_ne_rLast hd, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (rZero hd)]
      · simp only [V, ↓reduceIte]
        exact visBoxVal_le vKeep b
      · intro r _ hr; simp [V, hr]
      · intro hnot; exact (hnot h0in).elim
  have hmiss : missingColors st = {c, cThree d hd} := by
    ext c'
    simp only [missingColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hcr : c' ∈ rem
    · have hnot : ¬ (c' = c ∨ c' = cThree d hd) := by
        simpa [rem] using (Finset.mem_sdiff.mp hcr).2
      let idx := rem.equivFin ⟨c', hcr⟩
      let r : Fin d := ⟨idx.1, by have := idx.2; omega⟩
      have hrlt : r.1 < d - 1 := by have := idx.2; simp [r]; omega
      have hrne : r ≠ rLast hd := by simp [r, rLast, Fin.ext_iff]; omega
      have hCr : Cfun r = c' := by simp [Cfun, hrlt, r, idx]
      have hact : (st.2 c').isRight = true := by
        rw [← hCr, mkLevelVisStar_apply hm ⟨2 * m, by omega⟩ hCinj V (rLast hd) r]
        have h0 : (2 * m : ℕ) ≠ 0 := by omega
        simp [h0, hrne]
      simp [hact, hnot]
    · have hor : c' = c ∨ c' = cThree d hd := by
        by_contra hno; exact hcr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hno⟩)
      have hnotact : (st.2 c').isRight = false := by
        rcases hor with hcc' | hcc'
        · rw [hcc']
          have hClast : Cfun (rLast hd) = c := by simp [Cfun, rLast]
          rw [← hClast, mkLevelVisStar_apply hm ⟨2 * m, by omega⟩ hCinj V (rLast hd) (rLast hd)]
          have h0 : (2 * m : ℕ) ≠ 0 := by omega
          simp [h0]
        · rw [hcc']
          have hno : ∀ r, Cfun r ≠ cThree d hd := fun r hr => by
            by_cases hlt : r.1 < d - 1
            · simp only [Cfun, hlt, ↓reduceDIte] at hr
              exact (Finset.mem_sdiff.mp (rem.equivFin.symm ⟨r.1, by omega⟩).2).2 (by rw [hr]; simp)
            · simp only [Cfun, hlt, ↓reduceDIte] at hr; exact hc hr
          rw [mkLevelVisStar_apply_not_mem hm ⟨2 * m, by omega⟩ Cfun V (rLast hd) hno]; rfl
      simp [hnotact, hor]
  have htc : termColor d hd st = c := by
    unfold termColor; rw [hmiss]
    by_cases hcs : c = cStar d
    · subst hcs; simp
    · have hcs_not : cStar d ∉ ({c, cThree d hd} : Finset (Fin (d + 1))) := by
        simp [Ne.symm hcs, cStar_ne_cThree hd]
      have hsdiff : ({c, cThree d hd} : Finset (Fin (d + 1))) \ {cThree d hd} = {c} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩; exact rfl; exact (hne rfl).elim
        · rintro rfl; exact ⟨Or.inl rfl, hc⟩
      simp [hcs_not, hsdiff]
  have htd : termDeficit st = z := by
    apply visBox_ext; funext r
    simp only [termDeficit, visBoxVal]
    rw [starVisSum_mkLevelVisStar_term hm rfl hCinj V (rLast hd) (Sum.inr (Sum.inr r))]
    have h0in : rZero hd ∈ Finset.univ.erase (rLast hd) :=
      Finset.mem_erase.mpr ⟨rZero_ne_rLast hd, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (rZero hd)]
    · simp only [V, ↓reduceIte, vKeep, visBoxVal_mkVisBox]
      have hle : visBoxVal z r ≤ g r := visBoxVal_le z r
      have hval : (z r).1 = visBoxVal z r := rfl
      omega
    · intro r' _ hr'; simp [V, hr']
    · intro hnot; exact (hnot h0in).elim
  exact ⟨st, hst_mem, rfl, htc, htd⟩

/-- Side clopen set `{x | spec.side (x.1.1 nil).2.1 = s}` in any `FullTree spec`. -/
def sideSet {d : ℕ} [NeZero d] (spec : TreeSpec d) (s : Bool) : Set (FullTree spec) :=
  {x | spec.side (x.1.1 RWord.nil).2.1 = s}

theorem isClopen_sideSet {d : ℕ} [NeZero d] (spec : TreeSpec d) (s : Bool) :
    IsClopen (sideSet spec s) := by
  have hcont : Continuous (fun x : FullTree spec => spec.side (x.1.1 RWord.nil).2.1) :=
    continuous_of_discreteTopology.comp ((continuous_fst.comp continuous_snd).comp
      ((continuous_apply RWord.nil).comp (continuous_fst.comp continuous_subtypeVal)))
  exact ⟨isClosed_singleton.preimage hcont, (isOpen_discrete ({s} : Set Bool)).preimage hcont⟩

/-- Terminal set and terminal cells in a `T`-space (`visTreeSpec`). -/
def termSetT {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m) (a0 a1 g : Fin d → ℕ) (i : Bool) :
    Set (FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec) :=
  {x | (x.1.1 RWord.nil).2.1.1 = 2 * m}

def termCellT {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m) (a0 a1 g : Fin d → ℕ) (i : Bool)
    (c : Fin (d + 1)) (z : GBox g) :
    Set (FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec) :=
  {x | (x.1.1 RWord.nil).2.1.1 = 2 * m ∧
    termColor d hd ((partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil) = c ∧
    termDeficit ((partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil) = z}

/-- Terminal set and terminal cells in a `U`-space (`kTreeSpec`). -/
def termSetU {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m) (a0 a1 g : Fin d → ℕ) (i : Bool) :
    Set (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) :=
  {x | (x.1.1 RWord.nil).2.1.1 = 2 * m}

def termCellU {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m) (a0 a1 g : Fin d → ℕ) (i : Bool)
    (c : Fin (d + 1)) (z : GBox g) :
    Set (FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec) :=
  {x | (x.1.1 RWord.nil).2.1.1 = 2 * m ∧
    termColor d hd ((partialBlockSpec d hd m hm a0 a1 g i).projStar
      ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)) = c ∧
    termDeficit ((partialBlockSpec d hd m hm a0 a1 g i).projStar
      ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)) = z}

theorem continuous_rootVisStarT {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) :
    Continuous (fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec =>
      (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil) :=
  ((partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.continuous_bareStarAt RWord.nil).comp
    (continuous_fst.comp continuous_subtypeVal)

theorem continuous_rootVisStarU {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) :
    Continuous (fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec =>
      (partialBlockSpec d hd m hm a0 a1 g i).projStar
        ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)) := by
  let specB := partialBlockSpec d hd m hm a0 a1 g i
  have hproj : Continuous (specB.projStar (M := KMark d)) := by
    refine continuous_fst.prodMk (continuous_pi fun c => ?_)
    have hc : Continuous (fun s : specB.kTreeSpec.StarData => s.2 c) :=
      (continuous_apply c).comp continuous_snd
    have hmap : Continuous (fun p : Unit ⊕ (Fin (2 * m + 1) × (ThreeBox a0 a1 g × KMark d)) =>
        match p with
        | Sum.inl () => (Sum.inl () : Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))
        | Sum.inr (t', (v, _)) => Sum.inr (t', v)) :=
      (Continuous.sumElim (continuous_inl.comp (continuous_id : Continuous (id : Unit → Unit)))
        (continuous_inr.comp ((continuous_fst : Continuous (Prod.fst : Fin (2 * m + 1) × (ThreeBox a0 a1 g × KMark d) → _)).prodMk
          (continuous_fst.comp continuous_snd)))).congr fun p => by
        cases p with
        | inl u => cases u; rfl
        | inr q => rfl
    exact (hmap.comp hc).congr fun s => by
      dsimp only [Function.comp_apply]
      cases s.2 c with
      | inl u => cases u; rfl
      | inr q => rfl
  exact hproj.comp ((specB.kTreeSpec.continuous_bareStarAt RWord.nil).comp
    (continuous_fst.comp continuous_subtypeVal))

theorem isClopen_termSetT {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) : IsClopen (termSetT hd hm a0 a1 g i) := by
  have hc := continuous_rootVisStarT hd hm a0 a1 g i
  change IsClopen ((fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec =>
      (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil) ⁻¹'
    {st | st.1.1 = 2 * m})
  exact ⟨(isClosed_discrete _).preimage hc, (isOpen_discrete _).preimage hc⟩

theorem isClopen_termCellT {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) (c : Fin (d + 1)) (z : GBox g) :
    IsClopen (termCellT hd hm a0 a1 g i c z) := by
  have hc := continuous_rootVisStarT hd hm a0 a1 g i
  change IsClopen ((fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec =>
      (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.bareStarAt x.1.1 RWord.nil) ⁻¹'
    {st | st.1.1 = 2 * m ∧ termColor d hd st = c ∧ termDeficit st = z})
  exact ⟨(isClosed_discrete _).preimage hc, (isOpen_discrete _).preimage hc⟩

theorem isClopen_termSetU {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) : IsClopen (termSetU hd hm a0 a1 g i) := by
  have hc := continuous_rootVisStarU hd hm a0 a1 g i
  change IsClopen ((fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec =>
      (partialBlockSpec d hd m hm a0 a1 g i).projStar
        ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)) ⁻¹'
    {st | st.1.1 = 2 * m})
  exact ⟨(isClosed_discrete _).preimage hc, (isOpen_discrete _).preimage hc⟩

theorem isClopen_termCellU {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) (c : Fin (d + 1)) (z : GBox g) :
    IsClopen (termCellU hd hm a0 a1 g i c z) := by
  have hc := continuous_rootVisStarU hd hm a0 a1 g i
  change IsClopen ((fun x : FullTree (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec =>
      (partialBlockSpec d hd m hm a0 a1 g i).projStar
        ((partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.bareStarAt x.1.1 RWord.nil)) ⁻¹'
    {st | st.1.1 = 2 * m ∧ termColor d hd st = c ∧ termDeficit st = z})
  exact ⟨(isClosed_discrete _).preimage hc, (isOpen_discrete _).preimage hc⟩

theorem termCellT_nonempty {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) {c : Fin (d + 1)} (hc : c ≠ cThree d hd) (z : GBox g) :
    (termCellT hd hm a0 a1 g i c z).Nonempty := by
  obtain ⟨st, hst, htm, htc, htd⟩ := exists_termStar_with hd hm i hc z
  obtain ⟨x, hx⟩ := (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.exists_fullTree_with_rootStar st hst
  refine ⟨x, ?_, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hx; dsimp [bareStarAt] at h1; rw [h1]; exact htm
  · rw [hx]; exact htc
  · rw [hx]; exact htd

theorem termCellU_nonempty {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) {c : Fin (d + 1)} (hc : c ≠ cThree d hd) (z : GBox g) :
    (termCellU hd hm a0 a1 g i c z).Nonempty := by
  let specB := partialBlockSpec d hd m hm a0 a1 g i
  obtain ⟨st, hst, htm, htc, htd⟩ := exists_termStar_with hd hm i hc z
  have hact_ne : ∃ c₀ : Fin (d + 1), (st.2 c₀).isRight = true := by
    have hcard : (Finset.univ.filter fun c' : Fin (d + 1) => (st.2 c').isRight).card = d - 1 :=
      partialVisStar_card_term hst htm
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by rw [hcard]; omega : 0 < _)
    exact ⟨c₀, (Finset.mem_filter.mp hc₀).2⟩
  obtain ⟨c₀, hc₀⟩ := hact_ne
  obtain ⟨pos, _, hpos_inj⟩ := specB.exists_pos_inj_at st hst c₀ hc₀
  let sK := specB.mkKStar st pos (KMark.pt 0)
  have hproj : specB.projStar sK = st := by
    refine Prod.ext rfl (funext fun c' => ?_)
    simp only [projStar, mkKStar, sK]
    cases st.2 c' <;> rfl
  have hsK_allow : sK ∈ specB.kTreeSpec.allowedStar :=
    ⟨hproj ▸ hst, KMark.pt 0, pos, fun c₁ c₂ h1 h2 hne => by
      apply hpos_inj c₁ c₂ _ _ hne
      · simp only [sK, mkKStar] at h1; cases hst1 : st.2 c₁ <;> simp [hst1] at h1 ⊢
      · simp only [sK, mkKStar] at h2; cases hst2 : st.2 c₂ <;> simp [hst2] at h2 ⊢,
      fun c' t' vis km h => by
        simp only [sK, mkKStar] at h
        cases hst' : st.2 c' with
        | inl _ => simp [hst'] at h
        | inr p => simp [hst'] at h; exact h.2.2.symm⟩
  obtain ⟨x, hx⟩ := specB.kTreeSpec.exists_fullTree_with_rootStar sK hsK_allow
  refine ⟨x, ?_, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hx; dsimp [bareStarAt, sK, mkKStar] at h1; rw [h1]; exact htm
  · rw [hx, hproj]; exact htc
  · rw [hx, hproj]; exact htd

theorem isCantor_termCellT {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) {c : Fin (d + 1)} (hc : c ≠ cThree d hd) (z : GBox g) :
    IsCantor (termCellT hd hm a0 a1 g i c z) :=
  BaireCompletion.isCantor_of_isClopen (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.isCantor_fullTree
    (isClopen_termCellT hd hm a0 a1 g i c z) (termCellT_nonempty hd hm a0 a1 g i hc z)

theorem isCantor_termCellU {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    (a0 a1 g : Fin d → ℕ) (i : Bool) {c : Fin (d + 1)} (hc : c ≠ cThree d hd) (z : GBox g) :
    IsCantor (termCellU hd hm a0 a1 g i c z) :=
  BaireCompletion.isCantor_of_isClopen (partialBlockSpec d hd m hm a0 a1 g i).kTreeSpec.isCantor_fullTree
    (isClopen_termCellU hd hm a0 a1 g i c z) (termCellU_nonempty hd hm a0 a1 g i hc z)


end Charges
end Paper3
