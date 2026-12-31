import Paper11.JoinColors
import Paper11.Reserve

/-!
# Paper 11: the layers with their colors (Sections 9.2 and 10.2)

The frame has `d` extra layers. The pieces of the layers record the number of the layer and the two indices of the partitions. On a piece of the layer `i` at most two arms can
arrive, so there are enough colors for the identity and the further maps.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges

theorem locallyConstant_layers {n : ℕ} {X α : Type*} [TopologicalSpace X] {f : Fin n × X → α} (h : ∀ l, IsLocallyConstant fun x => f (l, x)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨l, x⟩
  have h1 := (IsLocallyConstant.iff_eventually_eq _).1 (h l) x
  rw [nhds_prod_eq, nhds_discrete, Filter.pure_prod]
  exact Filter.eventually_map.2 h1

namespace Reserve

variable {p : Par} {B : Base p.Fam} {n q : ℕ} (R : Reserve p B n) (hd : p.d = q * n) (hq : 0 < q) (hn : 0 < n)

/-- The colors that the internal maps avoid on a piece. -/
def avoid (p : Par) (a : Fin (p.d + 1) × (Fin p.d × Fin p.d)) : Finset (Fin (p.d + 1)) :=
  Fin.cases {p.three, cStar p.d} (fun i => {cStar p.d, Fin.castSucc i, Fin.castSucc a.2.1, Fin.castSucc a.2.2}) a.1

theorem star_mem_avoid (a : Fin (p.d + 1) × (Fin p.d × Fin p.d)) : cStar p.d ∈ avoid p a := by
  obtain ⟨l, v⟩ := a
  refine Fin.cases ?_ (fun i => ?_) l
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · exact Finset.mem_insert_self _ _

theorem exists_pal (a : Fin (p.d + 1) × (Fin p.d × Fin p.d)) :
    ∃ f : Fin (p.d - 2) → Fin (p.d + 1), Injective f ∧ (∀ j, f j ≠ cStar p.d) ∧ ((avoid p a).card ≤ 3 → ∀ j, f j ∉ avoid p a) := by
  have h3 := p.three_le
  by_cases h : (avoid p a).card ≤ 3
  · obtain ⟨f, h1, h2⟩ := exists_palette (avoid p a) (p.d - 2) (by omega)
    exact ⟨f, h1, fun j hj => h2 j (by rw [hj]; exact star_mem_avoid a), fun _ => h2⟩
  · obtain ⟨f, h1, h2⟩ := exists_palette ({cStar p.d} : Finset (Fin (p.d + 1))) (p.d - 2) (by rw [Finset.card_singleton]; omega)
    exact ⟨f, h1, fun j hj => h2 j (by rw [hj]; exact Finset.mem_singleton_self _), fun h' => absurd h' h⟩

/-- The two indices of a point of a layer. -/
noncomputable def indices (x : Fin (p.d + 1) × B.P) : Fin p.d × Fin p.d :=
  Fin.cases (0, 0) (fun i => (R.idx hd hq hn true i x.2, R.idx hd hq hn false i x.2)) x.1

theorem card_avoid (x : Fin (p.d + 1) × B.P) : (avoid p (x.1, R.indices hd hq hn x)).card ≤ 3 := by
  obtain ⟨l, x⟩ := x
  refine Fin.cases ?_ (fun i => ?_) l
  · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]; omega)
  · change ({cStar p.d, Fin.castSucc i, Fin.castSucc (R.idx hd hq hn true i x), Fin.castSucc (R.idx hd hq hn false i x)} : Finset (Fin (p.d + 1))).card ≤ 3
    rcases R.idx_two hd hq hn i x with h | h
    · rw [h, Finset.insert_idem]
      exact Finset.card_le_three
    · rw [h, Finset.pair_comm, Finset.insert_idem]
      exact Finset.card_le_three

/-- **The frame with `d` extra layers.** -/
noncomputable def frame (p₀ : B.P) : Frame p where
  B := B
  p₀ := p₀
  L := p.d
  Pe := Fin (p.d + 1) × (Fin p.d × Fin p.d)
  finite_Pe := inferInstance
  pc x := (x.1, R.indices hd hq hn x)
  pc_lc := locallyConstant_layers fun l => by
    refine Fin.cases ?_ (fun i => ?_) l
    · exact IsLocallyConstant.const ((0 : Fin (p.d + 1)), ((0 : Fin p.d), (0 : Fin p.d)))
    · exact ((R.idx_lc hd hq hn true i).prodMk (R.idx_lc hd hq hn false i)).comp fun v => (i.succ, v)
  pc_layer _ _ h := (Prod.mk.inj h).1
  pal a := (exists_pal a).choose
  pal_inj a := (exists_pal a).choose_spec.1
  pal_star a := (exists_pal a).choose_spec.2.1
  pal_three x j hx h := by
    refine (exists_pal (x.1, R.indices hd hq hn x)).choose_spec.2.2 (R.card_avoid hd hq hn x) j ?_
    rw [h, hx]
    exact Finset.mem_insert_self _ _

/-- The internal colors on a layer avoid the colors of the arms that can arrive there. -/
theorem pal_ne (p₀ : B.P) (i : Fin p.d) (x : B.P) (j : Fin (p.d - 2)) :
    (R.frame hd hq hn p₀).pal ((R.frame hd hq hn p₀).pc (i.succ, x)) j ≠ Fin.castSucc i ∧
      ∀ b, (R.frame hd hq hn p₀).pal ((R.frame hd hq hn p₀).pc (i.succ, x)) j ≠ Fin.castSucc (R.idx hd hq hn b i x) := by
  have h1 := (exists_pal (i.succ, R.indices hd hq hn (i.succ, x))).choose_spec.2.2 (R.card_avoid hd hq hn (i.succ, x)) j
  have h2 : avoid p (i.succ, R.indices hd hq hn (i.succ, x)) =
      {cStar p.d, Fin.castSucc i, Fin.castSucc (R.idx hd hq hn true i x), Fin.castSucc (R.idx hd hq hn false i x)} := rfl
  have h3 : ∀ c ∈ avoid p (i.succ, R.indices hd hq hn (i.succ, x)), (R.frame hd hq hn p₀).pal ((R.frame hd hq hn p₀).pc (i.succ, x)) j ≠ c := fun c hc h => by
    rw [← h] at hc; exact h1 hc
  refine ⟨h3 _ (by rw [h2]; simp), fun b => h3 _ ?_⟩
  rw [h2]
  cases b <;> simp

end Reserve

end Paper11
