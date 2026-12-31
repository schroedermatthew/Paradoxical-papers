import Paper5.GroveWindowClear

/-! # Integral transfers with zero sum on finite-stop orbits -/

noncomputable section
namespace Paper5.Grove.Family
open Classical TopologicalSpace Filter Topology Set Paper5.Fixed

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {A : Family Γ X ι}
local notation "W" => V Γ ι
local notation "Z" => A.Stopped
namespace Window

variable {U D T : Finset (V Γ ι)} {r : ℕ}
  {z w : A.Stopped} {f : C(A.Stopped,ℤ)}
variable [ContinuousConstSMul Γ X]

def Exact (A : Family Γ X ι) : AddSubgroup C(A.Stopped,ℤ) where
  carrier := {f | f ∈ differences Γ _ ∧ ∀ z : A.Stopped, (A.stops z).Finite →
    Function.HasFiniteSupport (fun g : Γ => f (g • z)) ∧ total Γ f z = 0}
  zero_mem' := ⟨(differences Γ _).zero_mem,fun z _ => by simp [total,Function.HasFiniteSupport]⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨(differences Γ _).add_mem hf hg,fun z hz => ?_⟩
    obtain ⟨ha,ea⟩ := hf' z hz
    obtain ⟨hb,eb⟩ := hg' z hz
    refine ⟨ha.add hb,?_⟩
    simp only [total,add_apply,finsum_add_distrib ha hb] at ea eb ⊢
    rw [ea,eb,zero_add]
  neg_mem' := by
    rintro f ⟨hf,hf'⟩
    refine ⟨(differences Γ _).neg_mem hf,fun z hz => ?_⟩
    obtain ⟨ha,ea⟩ := hf' z hz
    refine ⟨ha.neg,?_⟩
    simp only [total,neg_apply,finsum_neg_distrib] at ea ⊢
    rw [ea,neg_zero]


omit [ContinuousConstSMul Γ X] in
theorem support (hd : ∀ z, f z ≠ 0 → ∃ v ∈ D, v ∈ A.stops z)
    (hz : (A.stops z).Finite) :
    Function.HasFiniteSupport (fun g : Γ => f (g • z)) := by
  apply ((D.finite_toSet.prod hz).image (fun p => p.1.pos * p.2.pos⁻¹)).subset
  intro g hg
  obtain ⟨v,hv,e⟩ := hd _ hg
  have he : g⁻¹ • v ∈ A.stops z := (A.stop_act g z _).mp (by rw [smul_inv_smul];exact e)
  refine ⟨(v,g⁻¹ • v),⟨hv,he⟩,?_⟩
  change v.pos * (g⁻¹ * v.pos)⁻¹ = g
  simp

theorem transfer (g : Γ) (h : ∀ z, f z ≠ 0 → ∃ v ∈ T, v ∈ A.stops z) :
    pull g f - f ∈ Exact A := by
  refine ⟨by rw [←neg_sub]; exact (differences Γ _).neg_mem (sub_pull_mem _ _),fun z hz => ?_⟩
  have hf : Function.HasFiniteSupport (fun p : Γ => f (p • z)) := support h hz
  have hg : Function.HasFiniteSupport (fun p : Γ => f ((g*p) • z)) :=
    hf.preimage (Equiv.mulLeft g).injective.injOn
  simp only [total,sub_apply,pull_apply,←mul_smul]
  refine ⟨hg.sub hf,?_⟩
  rw [finsum_sub_distrib hg hf]
  exact sub_eq_zero.mpr (finsum_comp_equiv (Equiv.mulLeft g) (f := fun p : Γ => f (p • z)))


namespace Clearing

variable (R : Clearing A U D T f) (c : Finset (V Γ ι) → C(X,ℕ))

def part := ∑ p ∈ locations D, R.slot c p

theorem part_exact (ht : T.card = r) (hr : 0 < r) : R.part c ∈ Exact A := by
  have he : R.part c = ∑ p ∈ locations D, (pull p⁻¹ (R.cost c p) - R.cost c p) := by
    rw [Finset.sum_sub_distrib,R.cost_sum,sub_zero]
    rfl
  rw [he]
  apply AddSubgroup.sum_mem
  intro p _
  apply transfer (T := T)
  intro z hz
  rw [R.cost_apply] at hz
  have h : active c T z := by_contra fun hn => hz (ite_eq_right hn)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (ht.symm ▸ hr : 0 < T.card)
  exact ⟨v,hv,h.1 hv⟩

end Clearing

end Window
end Paper5.Grove.Family
