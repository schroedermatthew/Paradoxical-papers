import Paper3.ChargesDeficit

/-!
# Paper 3, §6.1: Universal positive old-edge-invariant rational charge on `T` spaces
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Charges
open TreeSpec BlockTreeSpec PartialForests TreeMarkov TableAlgebra

/-! ### Representing any allowed visible star (or `KMark` star) as an `ordStar` -/

/-- Every allowed visible star `st ∈ partialVisStar d m a0 a1 g i` is `ordStar` of a full or
deficient ordered list! -/
theorem exists_ordList_of_partialVisStar {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool}
    {st : Fin (2 * m + 1) × (Fin (d + 1) → Unit ⊕ (Fin (2 * m + 1) × ThreeBox a0 a1 g))}
    (hst : st ∈ partialVisStar d m a0 a1 g i) :
    ∃ (C : {C : Fin d → Fin (d + 1) // Function.Injective C}) (V : Fin d → ThreeBox a0 a1 g),
      (isFullList (Block := Unit) (C, V, (), Equiv.refl _) ∨
        isDeficientPair (Block := Unit) i st.1 (C, V, (), Equiv.refl _)) ∧
      mkLevelVisStar hm st.1 C.1 V (rLast hd) = st := by
  have hact_split := active_eq_fwd_union_bwd hst
  by_cases h0 : st.1.1 = 0
  · -- Level 0: all `d` active colors are forward.
    have hcard : (fwdColors st).card = d := (hst.2.1 h0).1
    have hb0 : (bwdColors st).card = 0 := (hst.2.1 h0).2
    let Cfun : Fin d → Fin (d + 1) := fun r => (((fwdColors st).equivFin.symm (Fin.cast hcard.symm r)).1)
    have hCinj : Function.Injective Cfun := fun r₁ r₂ h => by
      have h1 := Subtype.ext h
      have h2 := ((fwdColors st).equivFin.symm).injective h1
      exact Fin.ext (by simpa using Fin.ext_iff.mp h2)
    have hCmem : ∀ r : Fin d, Cfun r ∈ fwdColors st := fun r =>
      ((fwdColors st).equivFin.symm (Fin.cast hcard.symm r)).2
    have hVex : ∀ r : Fin d, ∃ v : ThreeBox a0 a1 g,
        st.2 (Cfun r) = Sum.inr ((⟨1, by omega⟩ : Fin (2 * m + 1)), v) := fun r => by
      have hm1 := (Finset.mem_filter.mp (hCmem r)).2
      rcases hm1 with ⟨lvl', v, hst_eq, hl'⟩
      exact ⟨v, by rwa [show lvl' = (⟨1, by omega⟩ : Fin (2 * m + 1)) from Fin.ext (by dsimp only; omega)] at hst_eq⟩
    let V : Fin d → ThreeBox a0 a1 g := fun r => Classical.choose (hVex r)
    have hVspec : ∀ r, st.2 (Cfun r) = Sum.inr (⟨1, by omega⟩, V r) := fun r => Classical.choose_spec (hVex r)
    have hmk : mkLevelVisStar hm st.1 Cfun V (rLast hd) = st := by
      refine Prod.ext rfl (funext fun c => ?_)
      by_cases hc : c ∈ fwdColors st
      · let r : Fin d := Fin.cast hcard ((fwdColors st).equivFin ⟨c, hc⟩)
        have hCr : Cfun r = c := by simp [Cfun, r]
        rw [← hCr, mkLevelVisStar_apply hm st.1 hCinj V (rLast hd) r, hVspec r]
        simp [h0]
      · have hno : ∀ r, Cfun r ≠ c := fun r h => hc (h ▸ hCmem r)
        rw [mkLevelVisStar_apply_not_mem hm st.1 Cfun V (rLast hd) hno]
        cases hstc : st.2 c with
        | inl u => cases u; rfl
        | inr p =>
          have hmemA : c ∈ fwdColors st ∪ bwdColors st := by
            rw [← hact_split.1]; simp [hstc]
          rcases Finset.mem_union.mp hmemA with hf | hb
          · exact (hc hf).elim
          · exact (Finset.notMem_empty c (Finset.card_eq_zero.mp hb0 ▸ hb)).elim
    have hadm : VisAdmissible a0 a1 g (levelSide i st.1) (fun r => visBoxVal (V r)) := by
      have hnt : st.1.1 < 2 * m := by omega
      have hsum : ∀ b, (∑ r : Fin d, visBoxVal (V r) b) = starVisSum st b := fun b => by
        rw [← hmk]; exact (starVisSum_mkLevelVisStar_nonterm hm hnt hCinj V (rLast hd) b).symm
      have hst_adm := hst.2.2.2.2.1 hnt
      refine ⟨fun r => by rw [hsum]; exact hst_adm.1 r, ?_⟩
      cases hs : levelSide i st.1 with
      | false =>
        have h2 := hst_adm.2; rw [hs] at h2
        exact ⟨fun r => by rw [hsum]; exact h2.1 r, fun r => by rw [hsum]; exact h2.2 r⟩
      | true =>
        have h2 := hst_adm.2; rw [hs] at h2
        exact ⟨fun r => by rw [hsum]; exact h2.1 r, fun r => by rw [hsum]; exact h2.2 r⟩
    refine ⟨⟨Cfun, hCinj⟩, V, ?_, hmk⟩
    by_cases hf : isFullList (Block := Unit) (⟨Cfun, hCinj⟩, V, (), Equiv.refl _)
    · exact Or.inl hf
    · exact Or.inr ⟨by omega, hadm, hf⟩
  · by_cases htm : st.1.1 = 2 * m
    · -- Terminal level `2 * m`: `d - 1` backward colors + complete with 1 missing color & complementary vector!
      have hbcard : (bwdColors st).card = d - 1 := (hst.2.2.2.1 htm).1
      have hf0 : (fwdColors st).card = 0 := (hst.2.2.2.1 htm).2
      have hmiss_ne : (Finset.univ \ bwdColors st).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hbcard]
        omega
      let cMiss : Fin (d + 1) := hmiss_ne.choose
      have hcMiss_not : cMiss ∉ bwdColors st := (Finset.mem_sdiff.mp hmiss_ne.choose_spec).2
      let Cfun : Fin d → Fin (d + 1) := fun r =>
        if hr : r.1 < d - 1 then
          ((bwdColors st).equivFin.symm ⟨r.1, by omega⟩).1
        else cMiss
      have hCinj : Function.Injective Cfun := fun r₁ r₂ h => by
        by_cases h1 : r₁.1 < d - 1
        · by_cases h2 : r₂.1 < d - 1
          · simp only [Cfun, h1, h2, ↓reduceDIte] at h
            have h3 := ((bwdColors st).equivFin.symm).injective (Subtype.ext h)
            exact Fin.ext (by simpa using Fin.ext_iff.mp h3)
          · simp only [Cfun, h1, h2, ↓reduceDIte] at h
            exact (hcMiss_not (h ▸ ((bwdColors st).equivFin.symm ⟨r₁.1, by omega⟩).2)).elim
        · by_cases h2 : r₂.1 < d - 1
          · simp only [Cfun, h1, h2, ↓reduceDIte] at h
            exact (hcMiss_not (h.symm ▸ ((bwdColors st).equivFin.symm ⟨r₂.1, by omega⟩).2)).elim
          · exact Fin.ext (by have := r₁.2; have := r₂.2; omega)
      have hVex : ∀ (r : Fin d) (hr : r.1 < d - 1),
          ∃ v : ThreeBox a0 a1 g,
            st.2 (Cfun r) = Sum.inr ((⟨st.1.1 - 1, by omega⟩ : Fin (2 * m + 1)), v) := fun r hr => by
        have hm1 : Cfun r ∈ bwdColors st := by
          simp only [Cfun, hr, ↓reduceDIte]; exact ((bwdColors st).equivFin.symm ⟨r.1, by omega⟩).2
        rcases (Finset.mem_filter.mp hm1).2 with ⟨lvl', v, hst_eq, hl'⟩
        exact ⟨v, by rwa [show lvl' = (⟨st.1.1 - 1, by omega⟩ : Fin (2 * m + 1)) from Fin.ext (by dsimp only; omega)] at hst_eq⟩
      let vComp : ThreeBox a0 a1 g :=
        mkVisBox (fun b => ThreeTotal a0 a1 g b - starVisSum st b) (fun b => Nat.sub_le _ _)
      let V : Fin d → ThreeBox a0 a1 g := fun r =>
        if hr : r.1 < d - 1 then Classical.choose (hVex r hr) else vComp
      have hmk : mkLevelVisStar hm st.1 Cfun V (rLast hd) = st := by
        refine Prod.ext rfl (funext fun c => ?_)
        by_cases hc : c ∈ bwdColors st
        · let idx := (bwdColors st).equivFin ⟨c, hc⟩
          let r : Fin d := ⟨idx.1, by have := idx.2; omega⟩
          have hrlt : r.1 < d - 1 := by have := idx.2; simp [r]; omega
          have hrne : r ≠ rLast hd := by simp [r, rLast, Fin.ext_iff]; omega
          have hCr : Cfun r = c := by simp [Cfun, hrlt, r, idx]
          rw [← hCr, mkLevelVisStar_apply hm st.1 hCinj V (rLast hd) r]
          simp only [h0, ↓reduceDIte]
          simp only [htm, hrne, ↓reduceDIte, ↓reduceIte, V, hrlt]
          have hsp := (Classical.choose_spec (hVex r hrlt)).symm
          simpa [htm] using hsp
        · by_cases hcm : c = cMiss
          · subst hcm
            have hClast : Cfun (rLast hd) = cMiss := by simp [Cfun, rLast]
            rw [← hClast, mkLevelVisStar_apply hm st.1 hCinj V (rLast hd) (rLast hd)]
            simp only [h0, ↓reduceDIte]
            simp only [htm, ↓reduceDIte, ↓reduceIte]
            cases hstc : st.2 cMiss with
            | inl u => cases u; rw [hClast, hstc]
            | inr p =>
              have hmemA : cMiss ∈ fwdColors st ∪ bwdColors st := by
                rw [← hact_split.1]; simp [hstc]
              rcases Finset.mem_union.mp hmemA with hf | hb
              · exact (Finset.notMem_empty cMiss (Finset.card_eq_zero.mp hf0 ▸ hf)).elim
              · exact (hc hb).elim
          · have hno : ∀ r, Cfun r ≠ c := fun r h => by
              by_cases hr : r.1 < d - 1
              · simp only [Cfun, hr, ↓reduceDIte] at h
                exact hc (h ▸ ((bwdColors st).equivFin.symm ⟨r.1, by omega⟩).2)
              · simp only [Cfun, hr, ↓reduceDIte] at h; exact hcm h.symm
            rw [mkLevelVisStar_apply_not_mem hm st.1 Cfun V (rLast hd) hno]
            cases hstc : st.2 c with
            | inl u => cases u; rfl
            | inr p =>
              have hmemA : c ∈ fwdColors st ∪ bwdColors st := by
                rw [← hact_split.1]; simp [hstc]
              rcases Finset.mem_union.mp hmemA with hf | hb
              · exact (Finset.notMem_empty c (Finset.card_eq_zero.mp hf0 ▸ hf)).elim
              · exact (hc hb).elim
      have hfull : isFullList (Block := Unit) (⟨Cfun, hCinj⟩, V, (), Equiv.refl _) := by
        unfold isFullList; funext b; simp only [Finset.sum_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (rLast hd))]
        have hsum_er : (∑ r ∈ Finset.univ.erase (rLast hd), visBoxVal (V r) b) = starVisSum st b := by
          rw [← hmk]; exact (starVisSum_mkLevelVisStar_term hm htm hCinj V (rLast hd) b).symm
        have hVlast : V (rLast hd) = vComp := by simp [V, rLast]
        rw [hsum_er, hVlast, visBoxVal_mkVisBox]
        have hle := hst.2.2.2.2.2 htm b
        omega
      exact ⟨⟨Cfun, hCinj⟩, V, Or.inl hfull, hmk⟩
    · -- Internal level `0 < st.1 < 2 * m`: `d - 1` backward colors + `1` forward color at `rLast hd`!
      have hnt : st.1.1 < 2 * m := by have := st.1.2; omega
      have hbcard : (bwdColors st).card = d - 1 := (hst.2.2.1 (Nat.pos_of_ne_zero h0) hnt).1
      have hfcard : (fwdColors st).card = 1 := (hst.2.2.1 (Nat.pos_of_ne_zero h0) hnt).2
      obtain ⟨cFwd, hcFwd_eq⟩ := Finset.card_eq_one.mp hfcard
      have hcFwd_mem : cFwd ∈ fwdColors st := by rw [hcFwd_eq]; simp
      have hcFwd_not_bwd : cFwd ∉ bwdColors st :=
        fun hb => Finset.disjoint_left.mp hact_split.2 hcFwd_mem hb
      let Cfun : Fin d → Fin (d + 1) := fun r =>
        if hr : r.1 < d - 1 then
          ((bwdColors st).equivFin.symm ⟨r.1, by omega⟩).1
        else cFwd
      have hCinj : Function.Injective Cfun := fun r₁ r₂ h => by
        by_cases h1 : r₁.1 < d - 1
        · by_cases h2 : r₂.1 < d - 1
          · simp only [Cfun, h1, h2, ↓reduceDIte] at h
            have h3 := ((bwdColors st).equivFin.symm).injective (Subtype.ext h)
            exact Fin.ext (by simpa using Fin.ext_iff.mp h3)
          · simp only [Cfun, h1, h2, ↓reduceDIte] at h
            exact (hcFwd_not_bwd (h ▸ ((bwdColors st).equivFin.symm ⟨r₁.1, by omega⟩).2)).elim
        · by_cases h2 : r₂.1 < d - 1
          · simp only [Cfun, h1, h2, ↓reduceDIte] at h
            exact (hcFwd_not_bwd (h.symm ▸ ((bwdColors st).equivFin.symm ⟨r₂.1, by omega⟩).2)).elim
          · exact Fin.ext (by have := r₁.2; have := r₂.2; omega)
      have hVbwd : ∀ (r : Fin d) (hr : r.1 < d - 1),
          ∃ v : ThreeBox a0 a1 g, st.2 (Cfun r) = Sum.inr (⟨st.1.1 - 1, by omega⟩, v) := fun r hr => by
        have hm1 : Cfun r ∈ bwdColors st := by
          simp only [Cfun, hr, ↓reduceDIte]; exact ((bwdColors st).equivFin.symm ⟨r.1, by omega⟩).2
        rcases (Finset.mem_filter.mp hm1).2 with ⟨lvl', v, hst_eq, hl'⟩
        exact ⟨v, by rwa [show lvl' = ⟨st.1.1 - 1, by omega⟩ from Fin.ext (by dsimp only; omega)] at hst_eq⟩
      have hVfwd : ∃ v : ThreeBox a0 a1 g, st.2 cFwd = Sum.inr (⟨st.1.1 + 1, by omega⟩, v) := by
        rcases (Finset.mem_filter.mp hcFwd_mem).2 with ⟨lvl', v, hst_eq, hl'⟩
        exact ⟨v, by rwa [show lvl' = ⟨st.1.1 + 1, by omega⟩ from Fin.ext (by dsimp only; omega)] at hst_eq⟩
      let V : Fin d → ThreeBox a0 a1 g := fun r =>
        if hr : r.1 < d - 1 then Classical.choose (hVbwd r hr) else Classical.choose hVfwd
      have hmk : mkLevelVisStar hm st.1 Cfun V (rLast hd) = st := by
        refine Prod.ext rfl (funext fun c => ?_)
        by_cases hc : c ∈ bwdColors st
        · let idx := (bwdColors st).equivFin ⟨c, hc⟩
          let r : Fin d := ⟨idx.1, by have := idx.2; omega⟩
          have hrlt : r.1 < d - 1 := by have := idx.2; simp [r]; omega
          have hrne : r ≠ rLast hd := by simp [r, rLast, Fin.ext_iff]; omega
          have hCr : Cfun r = c := by simp [Cfun, hrlt, r, idx]
          rw [← hCr, mkLevelVisStar_apply hm st.1 hCinj V (rLast hd) r]
          simp only [h0, htm, hrne, ↓reduceDIte, ↓reduceIte, V, hrlt]
          exact (Classical.choose_spec (hVbwd r hrlt)).symm
        · by_cases hcf : c = cFwd
          · rw [hcf]
            have hClast : Cfun (rLast hd) = cFwd := by simp [Cfun, rLast]
            rw [← hClast, mkLevelVisStar_apply hm st.1 hCinj V (rLast hd) (rLast hd)]
            simp only [h0, htm, ↓reduceDIte, ↓reduceIte, V, show ¬ (rLast hd).1 < d - 1 by simp [rLast]]
            rw [hClast]
            exact (Classical.choose_spec hVfwd).symm
          · have hno : ∀ r, Cfun r ≠ c := fun r h => by
              by_cases hr : r.1 < d - 1
              · simp only [Cfun, hr, ↓reduceDIte] at h
                exact hc (h ▸ ((bwdColors st).equivFin.symm ⟨r.1, by omega⟩).2)
              · simp only [Cfun, hr, ↓reduceDIte] at h; exact hcf h.symm
            rw [mkLevelVisStar_apply_not_mem hm st.1 Cfun V (rLast hd) hno]
            cases hstc : st.2 c with
            | inl u => cases u; rfl
            | inr p =>
              have hmemA : c ∈ fwdColors st ∪ bwdColors st := by
                rw [← hact_split.1]; simp [hstc]
              rcases Finset.mem_union.mp hmemA with hf | hb
              · rw [hcFwd_eq, Finset.mem_singleton] at hf; exact (hcf hf).elim
              · exact (hc hb).elim
      have hadm : VisAdmissible a0 a1 g (levelSide i st.1) (fun r => visBoxVal (V r)) := by
        have hsum : ∀ b, (∑ r : Fin d, visBoxVal (V r) b) = starVisSum st b := fun b => by
          rw [← hmk]; exact (starVisSum_mkLevelVisStar_nonterm hm hnt hCinj V (rLast hd) b).symm
        have hst_adm := hst.2.2.2.2.1 hnt
        refine ⟨fun r => by rw [hsum]; exact hst_adm.1 r, ?_⟩
        cases hs : levelSide i st.1 with
        | false =>
          have h2 := hst_adm.2; rw [hs] at h2
          exact ⟨fun r => by rw [hsum]; exact h2.1 r, fun r => by rw [hsum]; exact h2.2 r⟩
        | true =>
          have h2 := hst_adm.2; rw [hs] at h2
          exact ⟨fun r => by rw [hsum]; exact h2.1 r, fun r => by rw [hsum]; exact h2.2 r⟩
      refine ⟨⟨Cfun, hCinj⟩, V, ?_, hmk⟩
      by_cases hf : isFullList (Block := Unit) (⟨Cfun, hCinj⟩, V, (), Equiv.refl _)
      · exact Or.inl hf
      · exact Or.inr ⟨hnt, hadm, hf⟩

/-- Helper: extend a function `f : Fin d → Fin d` that is injective on `Finset.univ.erase (rLast hd)`
to a permutation `π : Equiv.Perm (Fin d)` agreeing with `f` on `Finset.univ.erase (rLast hd)`. -/
theorem exists_perm_agreeing_on_erase {d : ℕ} (hd : 3 ≤ d) (f : Fin d → Fin d)
    (hinj : ∀ r₁ r₂, r₁ ≠ rLast hd → r₂ ≠ rLast hd → f r₁ = f r₂ → r₁ = r₂) :
    ∃ π : Equiv.Perm (Fin d), ∀ r : Fin d, r ≠ rLast hd → π r = f r := by
  let S : Finset (Fin d) := (Finset.univ.erase (rLast hd)).image f
  have hScard : S.card = d - 1 := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h =>
      hinj a b (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 h)]
    simp
  have hmiss : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hScard]
    omega
  let yMiss : Fin d := hmiss.choose
  have hyMiss : yMiss ∉ S := (Finset.mem_sdiff.mp hmiss.choose_spec).2
  let g : Fin d → Fin d := fun r => if r = rLast hd then yMiss else f r
  have hginj : Function.Injective g := fun r₁ r₂ h => by
    by_cases h1 : r₁ = rLast hd
    · by_cases h2 : r₂ = rLast hd
      · exact h1.trans h2.symm
      · simp only [g, h1, h2, ↓reduceIte] at h
        exact (hyMiss (Finset.mem_image.mpr ⟨r₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, h.symm⟩)).elim
    · by_cases h2 : r₂ = rLast hd
      · simp only [g, h1, h2, ↓reduceIte] at h
        exact (hyMiss (Finset.mem_image.mpr ⟨r₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, h⟩)).elim
      · simp only [g, h1, h2, ↓reduceIte] at h
        exact hinj r₁ r₂ h1 h2 h
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun r hr => by simp [g, hr]⟩

/-- Check that `ordStar` with `mkE := fun v _ _ => v` equals `mkLevelVisStar`. -/
theorem ordStar_vis_eq_mkLevelVisStar {d m p0 p1 pg : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (lvl : Fin (2 * m + 1)) (L : OrdList d a0 a1 g Unit) :
    ordStar hd hm (fun v (_ : Unit) _ => v) lvl L = mkLevelVisStar hm lvl L.1.1 L.2.1 (rLast hd) :=
  rfl

/-- Check that `ordStar` for a full or deficient list lands in `specB.visTreeSpec.allowedStar`. -/
theorem ordStar_mem_visTreeSpec {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} {i : Bool} {Block : Type}
    (j : Fin (2 * m + 1)) {L : OrdList d a0 a1 g Block}
    (hL : isFullList L ∨ isDeficientPair i j L) :
    mkLevelVisStar hm j L.1.1 L.2.1 (rLast hd) ∈
      (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.allowedStar := by
  apply mkLevelVisStar_mem hm j L.1.2 L.2.1 (rLast hd)
  · intro hnt
    rcases hL with hf | hdef
    · exact visAdmissible_of_full hf _
    · exact hdef.2.1
  · intro htm b
    rcases hL with hf | hdef
    · have hsum_all : (∑ r : Fin d, visBoxVal (L.2.1 r) b) = ThreeTotal a0 a1 g b := by
        have := congrFun hf b; simpa [Finset.sum_apply] using this
      rw [← hsum_all]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    · exact (Nat.ne_of_lt hdef.1 htm).elim

/-- **§6.1 (`T`-spaces)**: On `FullTree (partialBlockSpec ...).visTreeSpec`, there exists a
single nonnegative rational clopen charge `ρ`, invariant under all old edges, such that
`ρ(O) > 0` simultaneously for every nonempty clopen `O`. -/
theorem exists_pos_invariant_charge_T {d m p0 p1 pg : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
    {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ} (i : Bool) :
    ∃ ρ : ClopenCharge (FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec) ℚ,
      (∀ U, 0 ≤ ρ.val U) ∧
      (∀ c, ρ.Preserves ρ ((partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec.fullTurn c)) ∧
      ∀ (O : Set (FullTree (partialBlockSpec d hd m hm a0 a1 g i).visTreeSpec))
        (hO : IsClopen O), O.Nonempty → 0 < ρ.val ⟨O, hO⟩ := by
  let specB := partialBlockSpec d hd m hm a0 a1 g i
  let spec := specB.visTreeSpec
  let mkE : ThreeBox a0 a1 g → Unit → Fin d → ThreeBox a0 a1 g := fun v _ _ => v
  let w := fullPlusDeficitWeight (m := m) (a0 := a0) (a1 := a1) (g := g) (Block := Unit) hd i
  have hpos_ex : ∃ j L, 0 < w j L := by
    obtain ⟨L, hL⟩ := fullLists_nonempty (a0 := a0) (a1 := a1) (g := g) (Block := Unit) hd
    exact ⟨⟨0, by omega⟩, L, fullPlusDeficitWeight_pos_of_full hd i ⟨0, by omega⟩ (Finset.mem_filter.mp hL).2⟩
  have hallow : ∀ j L, 0 < w j L → ordStar hd hm mkE j L ∈ spec.allowedStar := fun j L hpos => by
    have hL : isFullList L ∨ isDeficientPair i j L := by
      by_contra hno; push Not at hno
      have := fullPlusDeficitWeight_eq_zero_of_other hd i hno.1 hno.2
      linarith
    exact ordStar_mem_visTreeSpec hd hm j hL
  let B : BalancedStars spec :=
    ordListToBalancedStars hd hm spec.side spec.allowedStar spec.isClosed_allowedStar
      spec.nonempty_allowedStar spec.star_bipartite spec.star_deg spec.star_extend
      mkE w (fullPlusDeficitWeight_nonneg hd i) hpos_ex hallow
      (fullPlusDeficitWeight_balanced hd mkE i)
  -- Every allowed visible star lies in `B.stars`!
  have hall_stars : ∀ s ∈ spec.allowedStar, s ∈ B.stars := fun s hs => by
    obtain ⟨C, V, hCV, hmk⟩ := exists_ordList_of_partialVisStar hd hm hs
    let L : OrdList d a0 a1 g Unit := (C, V, (), Equiv.refl _)
    have hwpos : 0 < w s.1 L := by
      rcases hCV with hf | hdef
      · exact fullPlusDeficitWeight_pos_of_full hd i s.1 hf
      · exact fullPlusDeficitWeight_pos_of_deficient hd i hdef
    have hord : ordStar hd hm mkE s.1 L = s := hmk
    rw [← hord]
    exact mem_ordListToBalancedStars_stars hd hm spec.side spec.allowedStar spec.isClosed_allowedStar
      spec.nonempty_allowedStar spec.star_bipartite spec.star_deg spec.star_extend
      mkE w (fullPlusDeficitWeight_nonneg hd i) hpos_ex hallow
      (fullPlusDeficitWeight_balanced hd mkE i) s.1 L hwpos
  refine ⟨B.mkTreeMarkovCharge, B.mkTreeMarkovCharge_nonneg, B.mkTreeMarkovCharge_invariant,
    fun O hO hOne => ?_⟩
  obtain ⟨x₀, hx₀O⟩ := hOne
  have hx₀S : x₀ ∈ B.Supp := fun u hu => hall_stars _ (x₀.2.1.2.2.2.2 u hu)
  exact B.mkTreeMarkovCharge_pos_of_mem_supp hO hx₀O hx₀S


end Charges
end Paper3
