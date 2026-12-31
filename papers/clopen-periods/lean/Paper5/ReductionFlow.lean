import Paper5.ColorFlow

/-!
# Integer differences as a bounded flow (§14.1)

We choose the finite list of steps after fixing the free period model.
A summand h - h∘g contributes h along the step g and its negative at
the reverse step. This also gives the right value when g is an involution.
-/

namespace Paper5.Reduction
open Classical Finset
variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z]

theorem represent {f : C(Z,ℤ)} (hf : f ∈ differences G Z) :
    ∃ T : Finset G, ∀ S : Finset G, (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ t ∈ T, t ≠ 1 → t ∈ S) →
      ∃ u : G → C(Z,ℤ), (∀ s ∈ S, ∀ z, u s⁻¹ (s⁻¹ • z) = -u s z) ∧
        ∀ z, ∑ s ∈ S, u s z = f z := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨g,h,rfl⟩ := hf
    refine ⟨{g},fun S hs ht => ?_⟩
    by_cases hg : g = 1
    · exact ⟨fun _ => 0,by simp,by simp [hg]⟩
    have mem := ht g (mem_singleton_self _) hg
    let p (s : G) : C(Z,ℤ) := if s = g then h else 0
    refine ⟨fun s => p s - pull s⁻¹ (p s⁻¹),fun s _ z => ?_,fun z => ?_⟩
    · simp
    · have eq : ∑ s ∈ S, p s⁻¹ (s⁻¹ • z) = ∑ s ∈ S, p s (s • z) :=
        sum_nbij' Inv.inv Inv.inv hs hs (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
          (fun _ _ => rfl)
      simp only [sub_apply,pull_apply,sum_sub_distrib,eq]
      have val (s z) : p s z = if s = g then h z else 0 := by
        by_cases h : s = g <;> simp [p,h]
      simp [val,mem]
  | zero => exact ⟨∅,fun _ _ _ => ⟨fun _ => 0,by simp,by simp⟩⟩
  | add f g _ _ ih ik =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨T,hT⟩ := ik
    refine ⟨F ∪ T,fun S hs ht => ?_⟩
    obtain ⟨u,hu,eu⟩ := hF S hs (fun t h => ht t (mem_union_left _ h))
    obtain ⟨v,hv,ev⟩ := hT S hs (fun t h => ht t (mem_union_right _ h))
    exact ⟨fun s => u s + v s,fun s h z => by simp [hu s h,hv s h,add_comm],
      fun z => by simp [sum_add_distrib,eu,ev]⟩
  | neg f _ ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨T,fun S hs ht => ?_⟩
    obtain ⟨u,hu,eu⟩ := hT S hs ht
    exact ⟨fun s => -u s,fun s h z => by simp [hu s h],
      fun z => by simp [sum_neg_distrib,eu]⟩


theorem flow_map [CompactSpace Z] {S : Finset G} {k : ℕ}
    (symm : ∀ s ∈ S, s⁻¹ ∈ S) (u : G → C(Z,ℤ))
    (hu : ∀ s ∈ S, ∀ z, u s⁻¹ (s⁻¹ • z) = -u s z)
    (sum : ∀ z, ∑ s ∈ S, u s z = (k : ℤ)) :
    ∃ C : ℤ, (k : ℤ) < C ∧ ∃ p : C(Z,FlowSpace S (k : ℤ) C),
      (∀ (g : G) z, p (g • z) = g • p z) ∧
      ∀ z x s, |((p z).val x s).val| < C := by
  have fin : (⋃ s ∈ (S : Set G), Set.range (fun z => |u s z|)).Finite :=
    S.finite_toSet.biUnion fun s _ =>
      ((IsLocallyConstant.iff_continuous _).mpr (u s).continuous.abs).range_finite
  obtain ⟨m,hm⟩ := fin.bddAbove
  let M := max m (k : ℤ) + 1
  have km : (k : ℤ) < M := by unfold M; omega
  let f (s : G) := if s ∈ S then u s else (0 : C(Z,ℤ))
  have lt (s z) : |f s z| < M := by
    by_cases h : s ∈ S
    · have t : |u s z| ≤ m :=
        hm (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨h,Set.mem_range_self z⟩⟩)
      rw [show f s = u s from ite_eq_left h]
      unfold M
      omega
    · simp [f,h]
      omega
  let a (z : Z) (x s : G) : Set.Icc (-M) M :=
    ⟨f s (x⁻¹ • z),abs_le.mp (lt _ _).le⟩
  have valid (z) : (∀ x s, s ∉ S → (a z x s).val = 0) ∧
      (∀ x, ∀ s ∈ S, (a z (x*s) s⁻¹).val = -(a z x s).val) ∧
      ∀ x, ∑ s ∈ S, (a z x s).val = (k : ℤ) := by
    refine ⟨fun x s h => by simp [a,f,h],fun x s h => ?_,fun x => ?_⟩
    · simp [a,f,h,symm s h,mul_smul,hu s h]
    · refine Eq.trans (sum_congr rfl ?_) (sum (x⁻¹ • z))
      intro s h
      simp [a,f,h]
  let p : C(Z,FlowSpace S (k : ℤ) M) :=
    ⟨fun z => ⟨a z,valid z⟩,(continuous_pi fun x => continuous_pi fun s =>
      ((f s).continuous.comp (continuous_const_smul x⁻¹)).subtype_mk _).subtype_mk _⟩
  refine ⟨M,km,p,fun g z => ?_,fun _ _ _ => lt _ _⟩
  apply Subtype.ext
  funext x s
  apply Subtype.ext
  change f s (x⁻¹ • g • z) = f s ((g⁻¹ * x)⁻¹ • z)
  rw [mul_inv_rev,inv_inv,mul_smul]

end Paper5.Reduction
