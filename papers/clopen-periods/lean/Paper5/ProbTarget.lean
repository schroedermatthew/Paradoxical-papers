import Paper5.ProbSeed
import Paper5.ProbPush

/-!
# Amenability on the closed limit set

The fields in the source can have infinitely many symbols. We retain
one finite approximation per layer. Each resulting closed estimate
survives passage to a closed invariant subset of the limit.
-/

noncomputable section
namespace Paper5.Insert
open Set Topology TopologicalSpace AmenableModel

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
  {n : Index Γ → ℕ}

abbrev Target (B : Type) (n : Index Γ → ℕ) :=
  (B × ColorSpace Γ) × (∀ i, Field Γ (Fin (n i)))

def roundMap (f : ∀ i, C(DiscreteValue Γ,Fin (n i))) : C(Source Γ B,Target B n) where
  toFun x := (x.1,fun i t => f i (x.2 i t))
  continuous_toFun := continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun t =>
    (f i).continuous.comp ((Field.at_site t).comp ((continuous_apply i).comp continuous_snd)))

theorem amenable_target (L : Index Γ → Layer Γ) (tests : ∀ i, (L i).tests = i.1)
    (scale : ∀ i, (L i).δ = bound i)
    (v : ∀ i, Fin (n i) → LOne Γ) (f : ∀ i, C(DiscreteValue Γ,Fin (n i)))
    (prob : ∀ i j, (v i j).IsProb)
    (near : ∀ i (p : DiscreteValue Γ), p.val ∈ (L i).K → ‖p.val - v i (f i p)‖ ≤ (L i).δ)
    (X : SubMulAction Γ (Target B n))
    (incl : (X : Set (Target B n)) ⊆ closure (roundMap f '' admiss L 1)) :
    TopologicallyAmenable Γ X := by
  intro F ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  let i : Index Γ := (F,m)
  let a : C(Target B n,LOne Γ) := ⟨fun x => v i (x.2 i 1),
    (continuous_of_discreteTopology (f := v i)).comp
      ((Field.at_site 1).comp ((continuous_apply i).comp continuous_snd))⟩
  refine ⟨⟨fun x => a x.val,a.continuous.comp continuous_subtypeVal⟩,fun _ => prob _ _,
    fun g hg x => ?_⟩
  let d := (L i).δ
  have hd : 4*d < ε := by
    have h : bound i < ε/4 := hm
    unfold d
    rw [scale]
    linarith
  have hc : IsClosed {y : Target B n | ‖a (g • y) - LOne.move g (a y)‖ ≤ 4*d} :=
    isClosed_le ((a.continuous.comp (continuous_const_smul g)).sub
      ((LOne.move g).continuous.comp a.continuous)).norm continuous_const
  apply lt_of_le_of_lt _ hd
  refine closure_minimal ?_ hc (incl x.property)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨hk,b,hb,he⟩ := hy i
  have h₁ := he 1 g (by rwa [tests])
  rw [one_mul] at h₁
  have h₂ := rounded_error (near i _ (hk 1)) (near i _ (hk g⁻¹)) h₁
  change ‖v i (f i (y.2 i (g⁻¹ * 1))) - LOne.move g (v i (f i (y.2 i 1)))‖ ≤ 4*d
  rw [mul_one]
  exact h₂.trans (by unfold d; linarith)

end Paper5.Insert
