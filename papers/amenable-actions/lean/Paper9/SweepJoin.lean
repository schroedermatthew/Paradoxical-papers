import Paper9.SweepPile

/-! Adjoin disjoint translates of one clopen base. Only the exposed
levels D are charged to the error. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable [ContinuousConstSMul G X] [BorelSpace X]

lemma adjoin (p : State T η X) (symm : ∀ t ∈ T, t⁻¹ ∈ T)
    {U : Set X} (u : IsClopen U) (a : Apart S U)
    (d : (D.card : ℝ) ≤ η * S.card) (free : Disjoint p.P (pile S U))
    (e : ∀ g ∈ S, g ∉ D → ∀ t ∈ T, ∀ x ∈ U, t • (g • x) ∉ p.P →
      ∃ h ∈ S, t • (g • x) = h • x) :
    ∃ q : State T η X, q.P = p.P ∪ pile S U := by
  obtain ⟨f,c,m⟩ := on_pile u a
  let k (x : X) := if x ∈ pile S U then f x else p.step x
  have old (x) (h : x ∈ p.P) : k x = p.step x :=
    ite_eq_right (fun b => disjoint_left.mp free h b)
  have fresh (g) (hg : g ∈ S) (x) (hx : x ∈ U) : k (g • x) • (g • x) = x := by
    have l : g • x ∈ pile S U := in_pile.mpr ⟨g,hg,x,hx,rfl⟩
    simp [k,l,m _ hg _ hx]
  have good (x) (hx : x ∈ pile S U) (t) (ht : t ∈ T) (n : t • x ∉ p.P) :
      x ∈ pile D U ∨ t • x ∈ pile S U ∧ k x • x = k (t • x) • (t • x) := by
    obtain ⟨g,hg,z,hz,rfl⟩ := in_pile.mp hx
    by_cases hd : g ∈ D
    · exact Or.inl (in_pile.mpr ⟨g,hd,z,hz,rfl⟩)
    obtain ⟨h,hh,eq⟩ := e g hg hd t ht z hz n
    exact Or.inr ⟨in_pile.mpr ⟨h,hh,z,hz,eq.symm⟩,by rw [eq,fresh _ hg _ hz,fresh _ hh _ hz]⟩
  refine ⟨⟨p.P ∪ pile S U,p.D ∪ pile D U,p.cl.union (pile_cl _ u),
    p.cd.union (pile_cl _ u),k,?_,?_,?_⟩,rfl⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(Cut.test (pile_cl S u)).eventually_eq x,c.eventually_eq x,p.lc.eventually_eq x]
      with y h i j
    simp only [k,h,i,j]
  · intro μ hp hi
    apply (measureReal_union_le _ _).trans
    rw [measureReal_union free (pile_cl _ u).2.measurableSet,pile_eq μ u a,mul_add,← mul_assoc]
    exact add_le_add (p.cost μ hp hi) ((pile_le μ D u).trans
      (mul_le_mul_of_nonneg_right d measureReal_nonneg))
  intro t ht x hx
  by_cases b : x ∈ p.P ∨ t • x ∈ p.P
  · rcases p.cross t ht x b with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    exact Or.inr (Or.inr ⟨Or.inl h.1,Or.inl h.2.1,by rw [old _ h.1,old _ h.2.1,h.2.2]⟩)
  push Not at b
  rcases hx with (h|h)|(h|h)
  · exact (b.1 h).elim
  · exact (good _ h t ht b.2).elim (fun z => Or.inl (Or.inr z)) (fun z => Or.inr (Or.inr ⟨Or.inr h,Or.inr z.1,z.2⟩))
  · exact (b.2 h).elim
  have j := good _ h _ (symm t ht) (by simpa using b.1)
  rw [inv_smul_smul] at j
  exact Or.inr (j.imp Or.inr fun z => ⟨Or.inr z.1,Or.inr h,z.2.symm⟩)

end Paper9.Tower.Sweep
