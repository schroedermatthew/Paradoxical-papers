import Paper5.FixedDefect

/-! # Distinguishing the finite stabilizers of translated tuples -/

noncomputable section
namespace Paper5.Grove
open Paper4 Scale Classical TopologicalSpace

variable {Γ S : Type*} [Group Γ] [TopologicalSpace S] [MulAction Γ S]
  [CompactSpace S] [TotallySeparatedSpace S] [ContinuousConstSMul Γ S]

theorem palette (hf : ∀ (g : Γ) (s : S), IsOfFinOrder g → g • s = s → g = 1) (D : Finset Γ) :
    ∃ c : C(S,ℕ), ∀ s : S, ∀ p ∈ D, ∀ q ∈ D, IsOfFinOrder (q * p⁻¹) →
      c (p⁻¹ • s) = c (q⁻¹ • s) → p = q := by
  let J := {p : D × D // p.1.val ≠ p.2.val ∧ IsOfFinOrder (p.2.val * p.1.val⁻¹)}
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let A (x : J × S) := x.1.val.1.val⁻¹ • x.2
  let B (x : J × S) := x.1.val.2.val⁻¹ • x.2
  have ha : Continuous A := continuous_prod_of_discrete_left.mpr fun i =>
    continuous_const_smul i.val.1.val⁻¹
  have hb : Continuous B := continuous_prod_of_discrete_left.mpr fun i =>
    continuous_const_smul i.val.2.val⁻¹
  let U (a : Clopens S) := A ⁻¹' (a : Set S) ∩ B ⁻¹' (a : Set S)ᶜ
  have hu (a : Clopens S) : IsOpen (U a) :=
    (a.isClopen.isOpen.preimage ha).inter (a.isClopen.compl.isOpen.preimage hb)
  have h : Set.univ ⊆ ⋃ a, U a := by
    rintro ⟨i,s⟩ _
    have hn : A (i,s) ≠ B (i,s) := by
      intro e
      have he : i.val.1.val⁻¹ • s = i.val.2.val⁻¹ • s := e
      exact i.property.1 (mul_inv_eq_one.mp (hf (i.val.2.val * i.val.1.val⁻¹) s i.property.2
        (by rw [mul_smul,he,smul_inv_smul]))).symm
    obtain ⟨a,ha,h₁,h₂⟩ := exists_isClopen_of_totally_separated hn
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,h₁,h₂⟩
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover U hu h
  let F (s : S) (l : L) := charFn l.val s
  have hc : Continuous F := continuous_pi fun i => (charFn i.val).continuous
  let R := Set.range F
  let _ : Fintype R := (isCompact_range hc).finite_of_discrete.fintype
  let t : S → R := fun s => ⟨F s,s,rfl⟩
  let e := Fintype.equivFin R
  refine ⟨⟨fun s => (e (t s)).val,(show Continuous (fun r : R => (e r).val) from continuous_of_discreteTopology).comp (show Continuous t from hc.subtype_mk _)⟩,
    fun s p hp q hq hfin he => by_contra fun hn => ?_⟩
  let i : J := ⟨(⟨p,hp⟩,⟨q,hq⟩),hn,hfin⟩
  obtain ⟨a,ha,ha',hb'⟩ := Set.mem_iUnion₂.mp (hL (Set.mem_univ (i,s)))
  have e' := congrFun (congrArg Subtype.val (e.injective (Fin.ext he))) ⟨a,ha⟩
  change charFn a (A (i,s)) = charFn a (B (i,s)) at e'
  change A (i,s) ∈ a at ha'
  change B (i,s) ∉ a at hb'
  rw [charFn_apply,charFn_apply,ite_eq_left ha',ite_eq_right hb'] at e'
  exact one_ne_zero e'

end Paper5.Grove
