import Paper5.TwoForestsOmega

/-! # The upper divisibility in §8.4 -/

noncomputable section
namespace Paper5.Arrows.Family
open Classical TopologicalSpace Filter Topology

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n k : ℕ} (A : Family Γ X n k)
local notation "W" => Site Γ (Levels n)

def coeff (l : Levels n) : ℤ := if side l then 1 else -1

theorem coeff_sum (n : ℕ) : ∑ l : Levels n, coeff l = 1 := by
  simp [Fintype.sum_sum_type,coeff,side]

/-- An edge contributes at displacement g from l to j precisely when
the corresponding edge is present and its bit at the head is one. -/
def part (l : Levels n) (c : Fin (k+1)) (g : Γ) (j : Levels n) : C(A.Omega,ℤ) where
  toFun p := if A.edge p.val.1 ⟨1,l⟩ c = ⟨g,j⟩ then
    coeff j * ((p.val.2 ⟨g,j⟩).toNat : ℤ) else 0
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have h : Continuous fun q : A.Omega => q.val.2 ⟨g,j⟩ :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtypeVal)
    filter_upwards [((A.lc ⟨1,l⟩ c).comp_continuous A.proj.continuous).eventually_eq p,
      ((isOpen_discrete ({p.val.2 ⟨g,j⟩} : Set Bool)).preimage h).mem_nhds
        (x := p) rfl] with q he hb
    change A.edge q.val.1 _ _ = A.edge p.val.1 _ _ at he
    change q.val.2 ⟨g,j⟩ = p.val.2 ⟨g,j⟩ at hb
    rw [he,hb]

theorem shifted (l : Levels n) (c : Fin (k+1)) (g : Γ) (j : Levels n) (p : A.Omega) :
    A.part l c g j (g • p) =
      if A.edge p.val.1 ⟨g⁻¹,l⟩ c = ⟨1,j⟩ then
        coeff j * ((p.val.2 ⟨1,j⟩).toNat : ℤ) else 0 := by
  change (if A.edge (g • p.val.1) ⟨1,l⟩ c = ⟨g,j⟩ then
    coeff j * ((p.val.2 (g⁻¹ • Site.mk g j)).toNat : ℤ) else 0) = _
  have h : A.edge (g • p.val.1) ⟨1,l⟩ c = Site.mk g j ↔
      A.edge p.val.1 ⟨g⁻¹,l⟩ c = ⟨1,j⟩ := by
    rw [← (MulAction.injective g⁻¹).eq_iff,← A.eqv,inv_smul_smul]
    change A.edge p.val.1 ⟨g⁻¹ * 1,l⟩ c = Site.mk (g⁻¹ * g) j ↔ _
    rw [mul_one,inv_mul_cancel]
  have e : g⁻¹ • Site.mk g j = Site.mk 1 j := by
    change Site.mk (g⁻¹ * g) j = _
    rw [inv_mul_cancel]
  rw [h,e]

variable {T : Set Γ} [Fintype T] (ht : ∀ x w c, w.pos⁻¹ * (A.edge x w c).pos ∈ T)
local notation "I" => (Levels n × Fin (k+1)) × T

include ht in
theorem outgoing (p : A.Omega) (l : Levels n) (c : Fin (k+1)) :
    (∑ g : T, ∑ j, A.part l c g.val j p) =
      coeff l * ((p.val.2 (A.edge p.val.1 ⟨1,l⟩ c)).toNat : ℤ) := by
  have he := ht p.val.1 ⟨1,l⟩ c
  simp only [inv_one,one_mul] at he
  have hb : coeff (A.edge p.val.1 ⟨1,l⟩ c).layer = coeff l := by
    unfold coeff
    rw [A.block]
  generalize hhead : A.edge p.val.1 ⟨1,l⟩ c = w at he hb ⊢
  obtain ⟨u,i⟩ := w
  change u ∈ T at he
  rw [Finset.sum_eq_single (⟨u,he⟩ : T)]
  · rw [Finset.sum_eq_single i]
    · simp [part,hhead,hb]
    · intro j _ hj
      simp [part,hhead, Ne.symm hj]
    · simp
  · intro g _ hg
    have hn : u ≠ g.val := fun e => hg (Subtype.ext e.symm)
    simp [part,hhead,hn]
  · simp

include ht in
theorem incoming (p : A.Omega) (j : Levels n) :
    (∑ i : I, A.part i.1.1 i.1.2 i.2.val j (i.2.val • p)) =
      coeff j * ((p.val.2 ⟨1,j⟩).toNat : ℤ) := by
  simp only [shifted]
  cases h : p.val.2 ⟨1,j⟩ with
  | false => simp
  | true =>
    obtain ⟨⟨u,l⟩,c,he⟩ := p.property.1 _ h
    have hu := ht p.val.1 ⟨u,l⟩ c
    rw [he] at hu
    simp only [mul_one] at hu
    rw [Finset.sum_eq_single (((l,c),⟨u⁻¹,hu⟩) : I)]
    · simp [he]
    · rintro ⟨⟨l',c'⟩,g⟩ _ hn
      have ne : A.edge p.val.1 ⟨g.val⁻¹,l'⟩ c' ≠ ⟨1,j⟩ := by
        intro h'
        obtain ⟨e,rfl⟩ := A.inj _ _ _ _ _ (h'.trans he.symm)
        obtain ⟨rfl,rfl⟩ := Site.mk.inj e
        exact hn (by simp)
      exact ite_eq_right ne
    · simp

variable [CompactSpace X] [ContinuousConstSMul Γ X]

/-- Sum all vertex equations with coefficient +1 on the larger
block and -1 on the smaller one. These coefficients agree at both
ends of each edge, and their sum over the layers is one. -/
theorem upper : period Γ A.Omega ∣ k := by
  obtain ⟨T,hfin,ht⟩ := A.radius
  let _ : Fintype T := hfin.fintype
  let F := fun (i : (Levels n × Fin (k+1)) × T) j =>
    A.part i.1.1 i.1.2 i.2.val j
  apply (period_dvd_nat Γ A.Omega _).mpr
  have e : k • (1 : C(A.Omega,ℤ)) =
      ∑ i, ∑ j, (F i j - pull i.2.val (F i j)) := by
    ext p
    simp only [nsmul_eq_mul,mul_one,sum_apply,sub_apply,pull_apply,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ (α := (Levels n × Fin (k+1)) × T))
      (t := Finset.univ (α := Levels n)) (f := fun i j => F i j (i.2.val • p))]
    unfold F
    simp_rw [A.incoming ht]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [A.outgoing ht, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub,p.property.2]
    rw [← Finset.sum_mul,coeff_sum,one_mul]
    simp
  rw [e]
  exact AddSubgroup.sum_mem _ fun _ _ => AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _

end Paper5.Arrows.Family
