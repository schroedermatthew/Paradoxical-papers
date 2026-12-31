import Paper9.ProductsDefs
import Paper9.Isolation

/-! §5.4. The stabilizer of the partition atom eventually fixes the point. -/

open Set Filter
namespace Paper9

variable {G X : Type} [Group G]

private theorem finite_interval [(Subgroup.center G).FiniteIndex] (H : Subgroup G) :
    {L : Subgroup G | Subgroup.center G ⊓ H ≤ L ∧ L ≤ H}.Finite := by
  let f := QuotientGroup.mk' (Subgroup.center G)
  let I := {L : Subgroup G | Subgroup.center G ⊓ H ≤ L ∧ L ≤ H}
  let code := fun L : Subgroup G => f '' (L : Set G)
  have le {L K : Subgroup G} (hl : L ∈ I) (hk : K ∈ I) (h : code L = code K) : L ≤ K := by
    intro a ha
    obtain ⟨b,hb,he⟩ := (show f a ∈ code K by rw [← h]; exact ⟨a,ha,rfl⟩)
    have hm : b⁻¹ * a ∈ K := hk.1 ⟨QuotientGroup.eq.mp he,H.mul_mem (H.inv_mem (hk.2 hb)) (hl.2 ha)⟩
    exact (K.mul_mem_cancel_left (K.inv_mem hb)).mp hm
  exact (finite_univ (α := Set (G ⧸ Subgroup.center G))).of_injOn
    (f := code) (fun _ _ => mem_univ _) (fun _ hl _ hk he => le_antisymm (le hl hk he) (le hk hl he.symm))

/-- Apply (I) to the intersection of the point stabilizer H with B S,
where B is the central part of H. -/
theorem detect_motion [MulAction G X] (hf : LocallyFiniteGroup G) (h : ConditionI G) (x : X) :
    ∃ D : Set G, D.Finite ∧ ∀ S : Subgroup G, (∃ s ∈ S, s • x ≠ x) →
      ∃ d ∈ D, d • x ≠ x ∧ ∃ u ∈ S, d • x = u • x := by
  let H := MulAction.stabilizer G x
  let B := Subgroup.center G ⊓ H
  let : B.Normal := Subgroup.normal_of_le_center inf_le_left
  let : (Subgroup.center G).FiniteIndex := center_finiteIndex hf h
  choose T avoid hit using (show ConditionI G from h)
  let I := {L : Subgroup G | B ≤ L ∧ L ≤ H}
  refine ⟨⋃ L ∈ I, (T L : Set G), (finite_interval H).biUnion (fun _ _ => Finset.finite_toSet _),?_⟩
  rintro S ⟨s,hs,hm⟩
  let K := B ⊔ S
  let L := K ⊓ H
  have hl : L ∈ I := ⟨le_inf le_sup_left inf_le_right,inf_le_right⟩
  have hlt : L < K := lt_of_le_of_ne inf_le_left fun e =>
    hm (show s ∈ H from hl.2 (e.symm ▸ (show s ∈ K from (le_sup_right : S ≤ K) hs)))
  obtain ⟨d,hd,hk⟩ := hit L K hlt
  refine ⟨d,mem_iUnion₂.mpr ⟨L,hl,hd⟩,fun he => avoid L d hd ⟨hk,he⟩,?_⟩
  obtain ⟨b,hb,u,hu,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hk
  refine ⟨u,hu,?_⟩
  rw [← Subgroup.mem_center_iff.mp hb.1 u, mul_smul, show b • x = x from hb.2]

variable [TopologicalSpace X] [MulAction G X]

theorem ProductData.eventual_fix (D : ProductData G X) (hf : LocallyFiniteGroup G)
    (h : ConditionI G) (sep : ∀ x y, x ≠ y → ∃ j, ¬ D.P j x y)
    (x : X) : ∃ j, ∀ k ≥ j, ∀ g ∈ D.S k x, g • x = x := by
  obtain ⟨F,hF,test⟩ := detect_motion hf h x
  have ev : ∀ᶠ k in atTop, ∀ d ∈ F, d • x ≠ x → ¬ D.P k x (d • x) := by
    refine (eventually_all_finite hF).mpr fun d _ => ?_
    by_cases hd : d • x = x
    · simp [hd]
    obtain ⟨j,hj⟩ := sep _ _ (Ne.symm hd)
    filter_upwards [eventually_ge_atTop j] with k hk
    exact fun _ he => hj (D.refineP hk he)
  obtain ⟨j,hj⟩ := eventually_atTop.mp ev
  refine ⟨j, fun k hk g hg => ?_⟩
  by_contra hb
  obtain ⟨d,hd,hne,u,hu,he⟩ := test (D.S k x) ⟨g,hg,hb⟩
  apply hj k hk d hd hne
  rw [he]
  exact (D.mem_S.mp hu).2

end Paper9
