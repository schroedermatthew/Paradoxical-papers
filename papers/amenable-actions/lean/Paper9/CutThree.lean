import Paper8.FiberSelect
import Paper9.CutProposition
import Paper9.CutFolner

/-! §3. Three copies into two. Extend the input to all points of
the space by giving each inactive port its own dummy target. The
selection theorem retains one original move at every active point. -/

open Paper8.Fiber.Selection TopologicalSpace Set
open scoped Classical
noncomputable section
namespace Paper9.Cut

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    {A B : Set X} {a b : ℕ}

def padded (p : Packing G A B (Fin a × Port) (Fin b × Bool)) (ha : IsClopen A) :
    Triple G X (Fin a) (Fin b ⊕ (Fin a × Port)) where
  step i x := if x ∈ A then
    ((p.step i x).1, Sum.inl (p.step i x).2.1,(p.step i x).2.2)
    else (1,Sum.inr i,false)
  lc i := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(test ha).eventually_eq x,(p.lc i).eventually_eq x] with y h e
    simp only [h,e]
  inj i j x y e f := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx,hy] at e f
    · exact p.inj i j x y hx hy (Prod.ext e.1 e.2) f
    exact ⟨e,f⟩

variable {X : Type} [MetricSpace X] [MulAction G X] {A B : Set X}
    [CompactSpace X] [ZeroDimensionalSpace X] [ContinuousConstSMul G X]

theorem one_port (h : Paper8.TopologicallyAmenable G X) (ha : IsClopen A)
    (p : Packing G A B (Fin a × Port) (Fin b × Bool)) :
    ∃ t : Fin a → X → Port, (∀ i, IsLocallyConstant (t i)) ∧
      ∀ i j x y, x ∈ A → y ∈ A →
      (p.step (i,t i x) x).2.1 = (p.step (j,t j y) y).2.1 →
      (p.step (i,t i x) x).1 • x = (p.step (j,t j y) y).1 • y → i = j ∧ x = y := by
  let : MetricSpace (Fin a) := metrizableSpaceMetric (Fin a)
  obtain ⟨f,hf,free⟩ := (padded p ha).assignment h
  refine ⟨fun i x => f (i,x),fun i => hf.comp_continuous (continuous_const.prodMk continuous_id),?_⟩
  intro i j x y hx hy lab eq
  have same : (p.step (i,f (i,x)) x).2.2 = (p.step (j,f (j,y)) y).2.2 := by
    by_contra bad
    apply free (i,x) (j,y)
    simp only [Triple.rival,Triple.data,padded,hx,hy,ite_true]
    exact ⟨congrArg Sum.inl lab,bad,eq⟩
  obtain ⟨e,g⟩ := p.inj _ _ x y hx hy (Prod.ext lab same) eq
  exact ⟨congrArg (fun k : Fin a × Port => k.1) e,g⟩

theorem three_two (h : Paper8.TopologicallyAmenable G X) : ThreeTwo G X := by
  intro A B hA _ a b fit
  let i : Fin a × Port ≃ Fin (3*a) := Fintype.equivOfCardEq (by simp [Port,Nat.mul_comm])
  let j : Fin (2*b) ≃ Fin b × Bool := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let p := fit.some.relabel i.toEmbedding j.toEmbedding
  obtain ⟨t,ht,hg⟩ := one_port h hA p
  refine ⟨⟨fun k x => ((p.step (k,t k x) x).1,(p.step (k,t k x) x).2.1),?_,
    fun _ _ hx => p.into _ _ hx,hg⟩⟩
  exact fun k => (branch (ht k) (f := fun w => p.step (k,w)) (fun _ => p.lc _)).comp
    (fun z => (z.1,z.2.1))

theorem metric_case (h : Paper8.TopologicallyAmenable G X) : Unperforated G X :=
  proposition3 (three_two h)

end Paper9.Cut
