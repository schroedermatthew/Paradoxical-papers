import Paper9.OrbitGSeries

/-! The elementary cases of condition (N) in §9.1. -/

open Set MeasureTheory
namespace Paper9.OrbitG
open Embed
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X]

theorem fixed_condition (p : Series G)
    (fix : ∀ n, ∀ g : p.D n, ∀ x : X, g • x = x → g ∈ p.K n) :
    ConditionN G X := by
  refine ⟨p,?_⟩
  intro n μ _ _ g hg
  apply measure_mono_null _ (measure_empty (μ := μ))
  rintro x ⟨u,hu,e⟩
  have a := fix n (u⁻¹*g) x (by rw [mul_smul,← e,inv_smul_smul])
  exact (hg (by simpa using (p.K n).mul_mem hu a)).elim

theorem free_condition (free : Free G X) : ConditionN G X := by
  let p : Series G := ⟨fun _ => ⊤,monotone_const,fun _ => ⟨0,trivial⟩,
    fun _ => ⊥,fun _ => inferInstance,fun _ => inferInstance,monotone_const⟩
  apply fixed_condition p
  intro i g x h
  exact Subgroup.mem_bot.mpr (Subtype.ext (free x
    ((show g.val • x = x from h).trans (one_smul G x).symm)))

theorem locally_finite_condition [Countable G] (lf : LocallyFiniteGroup G) :
    ConditionN G X := by
  let D := chain G
  have f (n) : Finite (D n) := (lf (seg n)).to_subtype
  have up : Monotone (fun n => (⊤ : Subgroup (D n)).map (D n).subtype) := by
    rintro i j ij _ ⟨u,_,rfl⟩
    exact ⟨⟨_,chain_mono G ij u.property⟩,trivial,rfl⟩
  let p : Series G := ⟨D,chain_mono G,fun x => ⟨_,chain_mem G x _ (Nat.lt_succ_self _)⟩,
    fun _ => ⊤,fun _ => inferInstance,fun n => by have := f n; infer_instance,up⟩
  exact fixed_condition p (fun _ _ _ _ => trivial)

end Paper9.OrbitG
