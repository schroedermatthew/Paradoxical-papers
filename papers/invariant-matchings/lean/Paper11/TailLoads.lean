import Paper11.NullPart
import Paper11.StarLoads

/-!
# Paper 11: the loads on the conull set (Section 13.3)

Over the finite marks and the finite cycles the rule of Section 8.5 works for every number `k` of copies, without a coordinate of a vector. All sums are `k` outside the bad part, and
the load is locally constant there.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- The flow that uses only the finite marks. -/
def plainFlow (p : Par) (k : ℕ) : Flow p where
  k := k
  res := 0
  co _ _ _ := 0
  de _ _ := 0
  co_lc _ _ := IsLocallyConstant.const 0
  de_lc _ := IsLocallyConstant.const 0
  co_off _ _ _ _ := rfl
  co_inv _ _ _ _ := rfl
  de_le _ _ _ := Nat.zero_le _

namespace Frame

variable {p : Par} {S : Frame p} (J : S.Join) (k : ℕ) (κ : Fin (S.L + 1) × S.B.P → ℕ)

/-- **Outside the bad part all sums are `k`**, except on the layers. -/
theorem plain_sum {y : S.Y} (hy : y ∉ S.bad) (hκ : ∀ t q, y = S.kk t q → κ q = k) : ∑ n, (flowRecipe (plainFlow p k) J κ).load n y = k := by
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, t, z, rfl⟩ | ⟨t, u, rfl⟩ | ⟨t, q, rfl⟩
  · exact flow_old_fin _ _ _ fun h => hy (S.mem_bad_old.2 h)
  · exact flow_xx _ _ _ i t z
  · exact flow_ss _ _ _ t u
  · exact (flow_kk _ _ _ t q).trans (hκ t q rfl)

/-- **Outside the bad part the load is locally constant.** -/
theorem plain_relLC (F : Flow p) {κ : Fin (S.L + 1) × S.B.P → ℕ} (hκ : IsLocallyConstant κ) (n : NN p) : RelLC S.badᶜ ((flowRecipe F J κ).load n) := by
  have h1 := flow_isReg F J hκ 0
  have h2 : (flowRecipe F J κ).IsReg S.goodZone := ⟨h1.old, h1.dem, h1.mid, h1.fan, h1.al, h1.out, h1.stay, h1.go, RelLC.of_lc hκ⟩
  have h3 := Recipe.reg_load h2 n
  rwa [show S.badᶜ = S.goodZone.set from compl_compl _]

end Frame

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q) (θ : X.Choices)

/-- The bad part of the new space: the product of the bad part with the new coordinate. -/
def badV : Set X.V := X.up '' (X.S.bad ×ˢ univ)

theorem isClosed_badV : IsClosed X.badV := (X.S.isClosed_bad.prod isClosed_univ).isCompact.image X.emb_up.cont |>.isClosed

theorem mem_badV {y : X.S.Y} {ω : Cube} : X.up (y, ω) ∈ X.badV ↔ y ∈ X.S.bad :=
  ⟨fun ⟨v, hv, h⟩ => by rw [X.emb_up.inj h] at hv; exact hv.1, fun h => ⟨(y, ω), ⟨h, mem_univ _⟩, rfl⟩⟩

theorem ce_notMem_badV (e : Bool) (c : X.Ctr e) : X.ce e c ∉ X.badV := fun ⟨v, _, h⟩ => X.ce_ne_up e c v h.symm

open MeasureTheory in
/-- **The bad part is a null set.** -/
theorem vol_badV : X.vol X.badV = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨U, hU, hbU, h1⟩ := X.S.negl_bad ε hε
  have h2 : IsClopen (U ×ˢ (univ : Set Cube)) := hU.prod isClopen_univ
  have h3 : X.vol X.badV ≤ X.vol (X.up '' (U ×ˢ univ)) := measure_mono (image_mono (prod_mono hbU Subset.rfl))
  refine h3.trans ?_
  rw [zero_add, X.vol_val 0 (X.emb_up.isClopen_image h2), val_up]
  have h4 : (X.prodVal (U ×ˢ univ)).1 = (X.S.κ U).1 := by
    classical
    rw [prodVal, X.withCube_rect _ _ hU, NewCoord.ρ, X.N.κ_univ]; exact mul_one _
  rw [h4]
  exact (ENNReal.ofReal_le_ofReal h1.le).trans (le_of_eq (ENNReal.ofReal_coe_nnreal))

/-- **The loads on the conull set for `q > 1`.** Outside the bad part all sums are `k` and the load is locally constant. -/
theorem exists_tail_load {k : ℕ} (hk : q ∣ k) : ∃ f : Names p → X.V → ℕ, IsLoad (X.sys θ) f ∧ (∀ v ∉ X.badV, ∑ i, f i v = k) ∧ ∀ i, RelLC X.badVᶜ (f i) := by
  let F := plainFlow p k
  let r := Frame.flowRecipe F X.J (X.low k)
  refine ⟨X.lift θ r.load k, X.isLoad_lift θ (Frame.Recipe.isLoad _), fun v hv => ?_, fun i => ?_⟩
  · rcases X.cases_V v with ⟨⟨y, ω⟩, rfl⟩ | ⟨e, c, rfl⟩
    · have hy : y ∉ X.S.bad := fun h => hv (X.mem_badV.2 h)
      by_cases h : ∃ t x, y = X.S.kk t x
      · obtain ⟨t, x, rfl⟩ := h
        exact X.lift_sum_kk θ (fun s x => Frame.Recipe.sum_K _ s x) t x ω
      · rw [X.lift_sum_up θ fun t x h' => h ⟨t, x, h'⟩]
        exact Frame.plain_sum X.J k _ hy fun t x h' => (h ⟨t, x, h'⟩).elim
    · exact X.lift_sum_ce θ hk e c
  · rcases names_cases i with ⟨i, rfl⟩ | ⟨e, j, rfl⟩
    · exact RelLC.sigma fun a => by
        match a with
        | none => exact (Frame.plain_relLC X.J F (X.low_lc k) i).comp_continuous continuous_fst fun y hy h => hy (X.mem_badV.2 h)
        | some _ => exact RelLC.const 0
    · rw [show X.lift θ r.load k (armName e j) = X.armPart θ k e j from funext (X.lift_arm θ e j)]
      exact RelLC.of_lc (X.armPart_lc θ e j)

end Star

end Paper11
