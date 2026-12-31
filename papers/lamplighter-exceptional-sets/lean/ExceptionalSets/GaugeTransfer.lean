import ExceptionalSets.Dimension

/-! # §4.3. Transport the nonuniform cover estimate out of the return coordinates -/

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {S U : Set ℤ_[p]}

/-- The loss p^d also covers a ball coarser than d. Its pullback is charged
at precision zero, so no separate small-index exception is needed. -/
theorem cost_shift {C : ℝ} (cp : 0 < C) (d n : ℕ) :
    ballCost p C (n-d) ≤ (p:ℝ)^d * ballCost p C n := by
  have pos : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have pp := zero_lt_one.trans pos
  unfold ballCost
  rw [← mul_assoc,← zpow_natCast (p:ℝ) d,← zpow_add₀ pp.ne']
  refine mul_le_mul (zpow_le_zpow_right₀ pos.le (by omega))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) cp.le))
    (Real.exp_pos _).le (by positivity)
  exact add_le_add_left (by exact_mod_cast Nat.sub_le n d) _

/-- For each prefix and each target residue ball the preimage is contained
in a single residue ball with the indicated loss in precision. -/
theorem pull_ball (z : ℤ_[p]) (d n : ℕ) (v : iso p) (hv : Isometry v)
    (x : ℤ_[p]) : ∃ y, ∀ t, v (chart z d t) ∈ ball n x → t ∈ ball (n-d) y := by
  by_cases hit : ∃ y, v (chart z d y) ∈ ball n x
  · obtain ⟨y,hy⟩ := hit
    refine ⟨y,fun t ht => ?_⟩
    by_cases h : d ≤ n
    · rw [← chart_ball z d, Nat.add_sub_of_le h,← iso_ball v hv,same_ball hy]
      exact ht
    · rw [Nat.sub_eq_zero_of_le (by omega),residue,pow_zero]
      exact one_dvd _
  · exact ⟨0,fun t ht => False.elim (hit ⟨t,ht⟩)⟩

theorem pull_gauge {z : ℤ_[p]} {d : ℕ} {V : Set (iso p)} (fin : V.Finite)
    (metric : ∀ v ∈ V, Isometry v) (g : Gauge (pull z d V S)) : Gauge S := by
  obtain ⟨C,c,cp,pos,cover⟩ := g
  let := fin.fintype
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have ne : Nonempty V := by
    by_contra no
    have bad := cover Empty Empty.elim Empty.elim (by
      rintro _ ⟨v,hv,_⟩
      exact absurd ⟨⟨v,hv⟩⟩ no)
    simp only [Fintype.sum_empty] at bad
    exact pos.not_ge bad
  have vp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
  refine ⟨C,c / ((Fintype.card V:ℝ)*(p:ℝ)^d),cp,by positivity,?_⟩
  intro ι _ n x cov
  choose y sub using fun (v : V) (i : ι) =>
    pull_ball z d (n i) v.val (metric _ v.prop) (x i)
  have all : pull z d V S ⊆ ⋃ j : V × ι, ball (n j.2 - d) (y j.1 j.2) := by
    rintro t ⟨v,hv,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov h)
    exact mem_iUnion.mpr ⟨(⟨v,hv⟩,i),sub ⟨v,hv⟩ i _ hi⟩
  have sum : c ≤ ∑ j : V × ι, ballCost p C (n j.2 - d) := cover _ _ _ all
  rw [Fintype.sum_prod_type] at sum
  change c ≤ ∑ _ : V, ∑ i : ι, ballCost p C (n i - d) at sum
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  rw [div_le_iff₀ (by positivity),mul_comm _ ((Fintype.card V:ℝ)*(p:ℝ)^d),mul_assoc]
  refine sum.trans (mul_le_mul_of_nonneg_left ?_ vp.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => cost_shift cp d (n i)

/-- Theorem 1, with the normalized estimate isolated for Lemma 6.
The same constants work for countable covers of arbitrary relatively open
patches, and the normalized counts actually converge. -/
theorem theorem1_of_six
    (h6 : ∀ (u β : ℤ_[p]ˣ) (b : ℤ_[p]) (Y : Set ℤ_[p]),
      (∀ n : ℕ, 0 < n → β^n ≠ 1) → β.val ∈ ball 2 1 → IsCompact Y →
      Blocks (normalized u β b) Y → Gauge Y)
    {a : ℤ_[p]ˣ} {X : Set ℤ_[p]} (H : Exhaustion (generators a) X)
    (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    IsClosed H.stages.F ∧ IsNowhereDense H.stages.F ∧
      ∃ K ⊆ H.stages.F, K.Nonempty ∧ IsCompact K ∧ Minimal (generators a) K ∧
        ∀ O, IsOpen O → (K ∩ O).Nonempty →
          (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            (∀ᶠ s : ℕ in atTop, c*(p:ℝ)^s / s ≤ count s (K ∩ O)) ∧
            CoverCost (K ∩ O) C c) ∧
          Tendsto (box (K ∩ O)) atTop (𝓝 1) ∧ dimH (K ∩ O) = 1 := by
  obtain ⟨cl,thin,K,sub,ne,comp,min,counts⟩ := theorem1_count H ord
  have gauges (r : ℕ) (x : ℤ_[p]) (meet : (K ∩ ball r x).Nonempty) :
      Gauge (K ∩ ball r x) := by
    obtain ⟨z,d,V,u,β,b,fin,metric,inf,near,cpt,bl⟩ :=
      lemma3 ord comp (thin.mono sub) min meet
    exact pull_gauge fin metric (h6 u β b _ inf near cpt bl)
  refine ⟨cl,thin,K,sub,ne,comp,min,?_⟩
  intro O op meet
  exact patch_bounds (counts O op meet).1 (relatively_open comp gauges O op meet).1

#print axioms pull_gauge
#print axioms theorem1_of_six
end ExceptionalSets
