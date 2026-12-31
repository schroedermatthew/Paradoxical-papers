import Paper3.PartialStars

/-!
# Paper 3, §4.2: `partialBlockSpec`
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace PartialForests
open TreeSpec BlockTreeSpec TableAlgebra

/-- Every full visible vector tuple `∑ r, visBoxVal (V r) = ThreeTotal a0 a1 g` is admissible on
both sides and has every sub-sum `≤ ThreeTotal a0 a1 g`. -/
theorem visAdmissible_of_full {d p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    {V : Fin d → ThreeBox a0 a1 g} (hfull : (∑ r : Fin d, visBoxVal (V r)) = ThreeTotal a0 a1 g)
    (s : Bool) :
    VisAdmissible a0 a1 g s (fun r => visBoxVal (V r)) := by
  have hpt : ∀ b, (∑ r : Fin d, visBoxVal (V r) b) = ThreeTotal a0 a1 g b := fun b => by
    have := congrFun hfull b; simpa [Finset.sum_apply] using this
  refine ⟨fun r => by simpa [ThreeTotal, visTotal] using hpt (Sum.inr (Sum.inr r)), ?_⟩
  cases s with
  | false =>
    exact ⟨fun r => by simpa [ThreeTotal, visTotal] using hpt (Sum.inl r),
      fun r => by simpa [ThreeTotal, visTotal] using (hpt (Sum.inr (Sum.inl r))).le⟩
  | true =>
    exact ⟨fun r => by simpa [ThreeTotal, visTotal] using (hpt (Sum.inl r)).le,
      fun r => by simpa [ThreeTotal, visTotal] using hpt (Sum.inr (Sum.inl r))⟩

/-- Build a full `d`-tuple of `ThreeBox` vectors putting `v` at index `0`, `w - v` at index `1`,
and `0` elsewhere (`d ≥ 3`). -/
def pairFullVec {d p0 p1 pg : ℕ} {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ} {g : Fin pg → ℕ}
    (v : ThreeBox a0 a1 g) :
    Fin d → ThreeBox a0 a1 g :=
  fun r => if r.1 = 0 then v else if r.1 = 1 then visBoxSub v else visBoxZero _

theorem sum_pairFullVec {d p0 p1 pg : ℕ} (hd : 3 ≤ d) {a0 : Fin p0 → ℕ} {a1 : Fin p1 → ℕ}
    {g : Fin pg → ℕ} (v : ThreeBox a0 a1 g) :
    (∑ r : Fin d, visBoxVal (pairFullVec v r)) = ThreeTotal a0 a1 g := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
  · rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    simp only [pairFullVec, i0, i1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    exact visBoxVal_add_sub v
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h0 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
    have h1 : r.1 ≠ 1 := fun h => hr.2 (Fin.ext h)
    simp [pairFullVec, h0, h1]

/-- The partial-forest `BlockTreeSpec d` (§4.1–§4.2) with levels `P₀, A₀, ..., A_{m-1}, P_m`,
`P`-levels on side `i`, `A`-levels on side `!i`. -/
@[reducible] def partialBlockSpec (d : ℕ) [NeZero d] (hd : 3 ≤ d) (m : ℕ) (hm : 1 ≤ m)
    {p0 p1 pg : ℕ} (a0 : Fin p0 → ℕ) (a1 : Fin p1 → ℕ) (g : Fin pg → ℕ) (i : Bool) :
    BlockTreeSpec d where
  Col := Fin (d + 1)
  VType := Fin (2 * m + 1)
  side := levelSide i
  Vis := ThreeBox a0 a1 g
  visStar := partialVisStar d m a0 a1 g i
  nonempty_visStar := by
    let C : Fin d → Fin (d + 1) := fun r => ⟨r.1, by omega⟩
    have hC : Function.Injective C := fun x y h => Fin.ext (by simpa [C] using Fin.ext_iff.mp h)
    let V := pairFullVec (d := d) (visBoxZero (ThreeTotal a0 a1 g))
    have hfull := sum_pairFullVec hd (visBoxZero (ThreeTotal a0 a1 g))
    refine ⟨mkLevelVisStar hm ⟨0, by omega⟩ C V ⟨0, by omega⟩,
      mkLevelVisStar_mem hm ⟨0, by omega⟩ hC V ⟨0, by omega⟩
        (fun _ => visAdmissible_of_full hfull _) (fun h => by simp at h; omega)⟩
  visStar_bipartite := fun st hst c lvl' v h =>
    levelSide_adj i st.1 lvl' (hst.1 c lvl' v h)
  visStar_deg := fun st hst => by
    by_cases hnt : st.1.1 < 2 * m
    · rw [partialVisStar_card_nonterm hd hst hnt]; omega
    · have htm : st.1.1 = 2 * m := by have := st.1.2; omega
      rw [partialVisStar_card_term hst htm]; omega
  visStar_extend := fun st hst c lvl' v h => by
    obtain ⟨rest, hrest_inj, hrest_ne, _⟩ := exists_other_colors c c
    let C := placeFirst (by omega : 1 ≤ d) c rest
    have hC := placeFirst_injective (by omega : 1 ≤ d) hrest_inj hrest_ne
    have hC0 : C ⟨0, by omega⟩ = c := by simp [C, placeFirst]
    -- Choose index `a : Fin d` so that slot `0` (color `c`) faces `st.1`!
    let a : Fin d := if st.1.1 = lvl'.1 + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    -- Put `v` at slot `0` (color `c`); at nonterminals put `w - v` at slot `1` and `0` elsewhere;
    -- at terminals (`lvl' = 2 * m`, where slot `a = 1` is deleted!) put `0` on slots `1..d-1`!
    let V : Fin d → ThreeBox a0 a1 g :=
      if lvl'.1 = 2 * m then
        fun r => if r.1 = 0 then v else visBoxZero _
      else pairFullVec v
    have hmem : mkLevelVisStar hm lvl' C V a ∈ partialVisStar d m a0 a1 g i := by
      apply mkLevelVisStar_mem hm lvl' hC V a
      · intro hnt
        have hne : lvl'.1 ≠ 2 * m := by omega
        have hV : V = pairFullVec v := ite_eq_right hne
        rw [hV]
        exact visAdmissible_of_full (sum_pairFullVec hd v) _
      · intro htm b
        have hV : V = fun r => if r.1 = 0 then v else visBoxZero _ := ite_eq_left htm
        rw [hV]
        have ha1 : a = ⟨1, by omega⟩ := by
          have hnot : ¬ st.1.1 = lvl'.1 + 1 := by have := st.1.2; omega
          simp [a, hnot]
        have h0in : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ.erase a := by
          simp [ha1, Fin.ext_iff]
        rw [← Finset.add_sum_erase _ _ h0in]
        have hrest0 : ∑ r ∈ (Finset.univ.erase a).erase ⟨0, by omega⟩,
            visBoxVal (if r.1 = 0 then v else visBoxZero (ThreeTotal a0 a1 g)) b = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hne0 : r.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)
            simp [hne0]
        rw [hrest0, add_zero]
        simpa using visBoxVal_le v b
    refine ⟨mkLevelVisStar hm lvl' C V a, hmem, rfl, ?_⟩
    rw [← hC0, mkLevelVisStar_apply hm lvl' hC V a ⟨0, by omega⟩]
    have hV0 : V ⟨0, by omega⟩ = v := by by_cases htm : lvl'.1 = 2 * m <;> simp [V, htm, pairFullVec]
    rw [hV0]
    rcases hst.1 c lvl' v h with hfwd | hbwd
    · have hl0 : lvl'.1 ≠ 0 := by omega
      have hnot : ¬ st.1.1 = lvl'.1 + 1 := by omega
      have ha1 : a = ⟨1, by omega⟩ := by simp [a, hnot]
      have h0a : (⟨0, by omega⟩ : Fin d) ≠ a := by simp [ha1, Fin.ext_iff]
      have hpred : (⟨lvl'.1 - 1, by omega⟩ : Fin (2 * m + 1)) = st.1 := by
        apply Fin.ext; dsimp only; omega
      by_cases htm : lvl'.1 = 2 * m
      · simp only [hl0, ↓reduceDIte]; simp only [htm, h0a, ↓reduceDIte, ↓reduceIte]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
      · simp only [hl0, ↓reduceDIte]; simp only [htm, h0a, hpred, ↓reduceDIte, ↓reduceIte]
    · have hnt : lvl'.1 ≠ 2 * m := by have := st.1.2; omega
      have ha0 : a = ⟨0, by omega⟩ := by simp [a, hbwd]
      have hsucc : (⟨lvl'.1 + 1, by omega⟩ : Fin (2 * m + 1)) = st.1 := by
        apply Fin.ext; dsimp only; omega
      by_cases hl0 : lvl'.1 = 0
      · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 1)) = st.1 := by
          apply Fin.ext; dsimp only; omega
        simp only [hl0, h1, ↓reduceDIte]
      · simp only [hl0, hnt, ha0, hsucc, ↓reduceDIte, ↓reduceIte]

end PartialForests
end Paper3
