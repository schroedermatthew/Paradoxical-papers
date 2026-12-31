import Paper11.Divisible
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Paper 11, Lemma 4 (Section 4.3): filling pairs on products

Let `ν'` be a positive charge on the clopen sets of `Y` with values in a field `k`, and let `P` carry a filling pair with masses in a larger field
`F` and charges in a vector space over `k`. On `Y × P` take the product mass, and the product charge with an additional term. If every nonempty
clopen set contains a rectangle on whose clopen subsets the additional term vanishes, then the pair on the product is filling.

The text states this for `k = ℚ`. The same proof is used with `k = F` in Lemma 15.
-/

namespace Paper11

open Set Function

variable {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P] [CompactSpace Y] [CompactSpace P] {k F Γ : Type*} [Field k] [Field F]
  [LinearOrder F] [IsStrictOrderedRing F] [Algebra k F] [AddCommGroup Γ] [Module k Γ]

/-- The product of a mass with values in `k` and a mass with values in `F`. -/
noncomputable def massProd (ν' : Charge Y k) (ν : Charge P F) : Charge (Y × P) F := mulCharge (ν'.map (algebraMap k F).toAddMonoidHom) ν

/-- The product of a mass with values in `k` and a charge. -/
noncomputable def chargeProd (ν' : Charge Y k) (μ : Charge P Γ) : Charge (Y × P) Γ := ν'.prod (smulAddHom k Γ) μ

theorem massProd_rect (ν' : Charge Y k) (ν : Charge P F) {B : Set Y} (hB : IsClopen B) (V : Set P) :
    massProd ν' ν (B ×ˢ V) = algebraMap k F (ν' B) * ν V := mulCharge_rect _ _ hB V

theorem chargeProd_rect (ν' : Charge Y k) (μ : Charge P Γ) {B : Set Y} (hB : IsClopen B) (V : Set P) :
    chargeProd ν' μ (B ×ˢ V) = ν' B • μ V := Charge.prod_rect _ _ _ hB V

/-- **Lemma 4.** -/
theorem lemma4 {ν' : Charge Y k} (hpos : PosOn (ν'.map (algebraMap k F).toAddMonoidHom) univ) {ν : Charge P F} {μ : Charge P Γ}
    (hfill : FillsOn (ν.pair μ) univ) {a : k} (ha : a ≠ 0) {κ : Charge (Y × P) Γ}
    (hκ : ∀ U : Set (Y × P), IsClopen U → U.Nonempty → ∃ B V, IsClopen B ∧ IsClopen V ∧ B.Nonempty ∧ V.Nonempty ∧ B ×ˢ V ⊆ U ∧
      ∀ W ⊆ B ×ˢ V, IsClopen W → κ W = 0) :
    FillsOn ((massProd ν' ν).pair (κ + chargeProd (ν'.map (AddMonoidHom.mulLeft a)) μ)) univ := by
  have hνpos : PosOn ν univ := fun U hU hUc hne => hfill.pos U hU hUc hne
  have hνdiv : DivOn ν univ := fun U hU hUc r hr0 hr => by
    obtain ⟨U', h1, h2, h3⟩ := hfill.fill U hU hUc r hr0 hr 0
    exact ⟨U', h1, h2, congrArg Prod.fst h3⟩
  have hmpos : PosOn (massProd ν' ν) univ := hpos.prod hνpos
  have hmdiv : DivOn (massProd ν' ν) univ := DivOn.prod hpos hνdiv
  refine ⟨fun U hU hUc hne => hmpos U hU hUc hne, fun U _ hUc r hr0 hr w => ?_⟩
  change r < massProd ν' ν U at hr
  -- a small rectangle on which the additional term vanishes
  have hne : U.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [Charge.empty] at hr
    exact absurd hr (not_lt.2 hr0.le)
  obtain ⟨B, V₀, hB, hV₀, hBne, hV₀ne, hBV₀, hκ0⟩ := hκ U hUc hne
  have hb : 0 < algebraMap k F (ν' B) := hpos B (subset_univ _) hB hBne
  have hb0 : ν' B ≠ 0 := fun h => by rw [h, map_zero] at hb; exact lt_irrefl _ hb
  have hv := hνpos V₀ (subset_univ _) hV₀ hV₀ne
  set s := min r (massProd ν' ν U - r) with hs
  have hs0 : 0 < s := lt_min hr0 (sub_pos.2 hr)
  obtain ⟨V, hVV₀, hV, hVm⟩ : ∃ V ⊆ V₀, IsClopen V ∧ 0 < ν V ∧ algebraMap k F (ν' B) * ν V < s := by
    obtain ⟨V, h1, h2, h3⟩ := hνdiv V₀ (subset_univ _) hV₀ (min (ν V₀ / 2) (s / algebraMap k F (ν' B) / 2)) (by positivity)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hv))
    refine ⟨V, h1, h2, by rw [h3]; positivity, ?_⟩
    rw [h3]
    have h4 : min (ν V₀ / 2) (s / algebraMap k F (ν' B) / 2) ≤ s / algebraMap k F (ν' B) / 2 := min_le_right _ _
    calc algebraMap k F (ν' B) * _ ≤ algebraMap k F (ν' B) * (s / algebraMap k F (ν' B) / 2) := mul_le_mul_of_nonneg_left h4 hb.le
      _ = s / 2 := by field_simp
      _ < s := half_lt_self hs0
  have hBV : B ×ˢ V ⊆ U := (prod_mono subset_rfl hVV₀).trans hBV₀
  have hBVc : IsClopen (B ×ˢ V) := hB.prod hV
  have hm : massProd ν' ν (B ×ˢ V) = algebraMap k F (ν' B) * ν V := massProd_rect _ _ hB V
  obtain ⟨hm1, hm2⟩ := lt_min_iff.1 (hm ▸ hVm.2 : massProd ν' ν (B ×ˢ V) < s)
  have hmp : 0 < massProd ν' ν (B ×ˢ V) := by rw [hm]; exact mul_pos hb hVm.1
  -- the rest of the mass outside the rectangle
  obtain ⟨U₁, h1, h2, h3⟩ := hmdiv (U \ B ×ˢ V) (subset_univ _) (hUc.diff hBVc) (r - massProd ν' ν (B ×ˢ V) / 2) (by linarith)
    (by rw [Charge.diff _ hUc hBVc hBV]; linarith)
  set μ' := κ + chargeProd (ν'.map (AddMonoidHom.mulLeft a)) μ with hμ'
  -- the correction inside the rectangle
  obtain ⟨V', h4, h5, h6⟩ := hfill.fill V (subset_univ _) hV (ν V / 2) (half_pos hVm.1) (half_lt_self hVm.1) ((a * ν' B)⁻¹ • (w - μ' U₁))
  have h7 : ν V' = ν V / 2 := congrArg Prod.fst h6
  have h8 : μ V' = (a * ν' B)⁻¹ • (w - μ' U₁) := congrArg Prod.snd h6
  have h9 : B ×ˢ V' ⊆ B ×ˢ V := prod_mono subset_rfl h4
  refine ⟨U₁ ∪ B ×ˢ V', union_subset (h1.trans sdiff_subset) (h9.trans hBV), h2.union (hB.prod h5), ?_⟩
  rw [Charge.union _ h2 (hB.prod h5) (disjoint_left.2 fun x hx hx' => (h1 hx).2 (h9 hx'))]
  refine Prod.ext ?_ ?_
  · change massProd ν' ν U₁ + massProd ν' ν (B ×ˢ V') = r
    rw [h3, hm, massProd_rect _ _ hB V', h7]; ring
  · change μ' U₁ + μ' (B ×ˢ V') = w
    have h10 : μ' (B ×ˢ V') = (a * ν' B) • μ V' := by
      rw [hμ', Charge.add_apply, hκ0 _ (h9.trans (prod_mono subset_rfl hVV₀)) (hB.prod h5), zero_add, chargeProd_rect _ _ hB]; rfl
    rw [h10, h8, smul_smul, mul_inv_cancel₀ (mul_ne_zero ha hb0), one_smul]
    abel

/-- The case without an additional term. -/
theorem fillsOn_prod {ν' : Charge Y k} (hpos : PosOn (ν'.map (algebraMap k F).toAddMonoidHom) univ) {ν : Charge P F} {μ : Charge P Γ}
    (hfill : FillsOn (ν.pair μ) univ) : FillsOn ((massProd ν' ν).pair (chargeProd ν' μ)) univ := by
  have h := lemma4 hpos hfill (one_ne_zero (α := k)) (κ := 0) fun U hU hne => by
    obtain ⟨B, V, h1, h2, h3, h4, h5⟩ := exists_rect hU hne
    exact ⟨B, V, h1, h2, h3, h4, h5, fun _ _ _ => rfl⟩
  refine h.congr fun U _ _ => ?_
  have h1 : (ν'.map (AddMonoidHom.mulLeft (1 : k))) = ν' := by
    cases ν'
    simp only [Charge.map, AddMonoidHom.coe_mulLeft, one_mul]
  rw [h1]
  refine Prod.ext rfl ?_
  change chargeProd ν' μ U = 0 + chargeProd ν' μ U
  rw [zero_add]

omit [CompactSpace P] in
/-- A filling pair stays filling if its mass is multiplied by a positive number. The text obtains this from Lemma 4 with a one-point space. -/
theorem FillsOn.scale {ν : Charge P F} {μ : Charge P Γ} {A : Set P} (h : FillsOn (ν.pair μ) A) {c : F} (hc : 0 < c) :
    FillsOn ((ν.map (AddMonoidHom.mulLeft c)).pair μ) A := by
  refine ⟨fun U hU hUc hne => mul_pos hc (h.pos U hU hUc hne), fun U hU hUc r hr0 hr w => ?_⟩
  have hr' : r < c * ν U := hr
  obtain ⟨U', h1, h2, h3⟩ := h.fill U hU hUc (r / c) (div_pos hr0 hc) (by rwa [div_lt_iff₀ hc, mul_comm]) w
  refine ⟨U', h1, h2, Prod.ext ?_ (show μ U' = w from congrArg Prod.snd h3)⟩
  change c * ν U' = r
  rw [show ν U' = r / c from congrArg Prod.fst h3, mul_div_cancel₀ _ hc.ne']

end Paper11
