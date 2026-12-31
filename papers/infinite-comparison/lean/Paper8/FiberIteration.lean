import Paper8.FiberReserve

/-! §8.6. Iterate a single extra-source packing using tagged sums.
All copies are whole copies until the last step into the target. -/

open Filter
open scoped Classical
namespace Paper8.Fiber.Selection.Packing
variable {H Z I J L : Type} [Group H] [MetricSpace Z] [MulAction H Z]
    [ContinuousConstSMul H Z]

theorem follow (p : Packing H Z I J) (q : Packing H Z J L) :
    ∃ r : Packing H Z I L, ∀ i x, ∃ j y, (r.step i x).1 • x = (q.step j y).1 • y := by
  let b (i : I) (x : Z) := q.step (p.step i x).2 ((p.step i x).1 • x)
  have bl (i : I) : IsLocallyConstant (b i) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h := (q.lc (p.step i x).2).comp_continuous (continuous_const_smul (p.step i x).1)
    filter_upwards [(p.lc i).eventually_eq x,h.eventually_eq x] with y hy e
    unfold b
    rw [hy]
    exact e
  let r (i : I) (x : Z) := ((b i x).1 * (p.step i x).1,(b i x).2)
  have hr (i : I) : IsLocallyConstant (r i) :=
    (bl i).comp₂ (p.lc i) (fun u v => (u.1 * v.1,u.2))
  refine ⟨⟨r,hr,?_⟩,fun i x => ⟨(p.step i x).2,(p.step i x).1 • x,mul_smul _ _ _⟩⟩
  intro i k x y h e
  change ((b i x).1 * (p.step i x).1) • x = ((b k y).1 * (p.step k y).1) • y at e
  rw [mul_smul,mul_smul] at e
  have eq := q.inj (p.step i x).2 (p.step k y).2 ((p.step i x).1 • x)
    ((p.step k y).1 • y) h e
  exact p.inj i k x y eq.1 eq.2

omit [ContinuousConstSMul H Z] in
theorem plus {n : ℕ} (p : Packing H Z (Fin n) J) :
    Nonempty (Packing H Z (Fin (n+1)) (J ⊕ Unit)) := by
  let a (i : Fin n) (x : Z) : H × (J ⊕ Unit) := ((p.step i x).1,.inl (p.step i x).2)
  let b : Fin (n+1) → Z → H × (J ⊕ Unit) := Fin.cons (fun _ => (1,.inr ())) a
  refine ⟨⟨b,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact .const _
    | succ i =>
      rw [show b i.succ = a i from Fin.cons_succ _ _ _]
      exact (p.lc i).comp (fun t => (t.1,(Sum.inl t.2 : J ⊕ Unit)))
  · intro i k x y h e
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp only [b,Fin.cons_zero,Fin.cons_succ,a,one_smul,Sum.inl.injEq,reduceCtorEq] at h e ⊢
    · exact ⟨trivial,e⟩
    · have r := p.inj _ _ _ _ h e
      exact ⟨congrArg Fin.succ r.1,r.2⟩

theorem iterate (p : Packing H Z (J ⊕ Unit) J) (n : ℕ) :
    Nonempty (Packing H Z (Fin n) J) := by
  induction n with
  | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨q⟩ := ih
    obtain ⟨a⟩ := q.plus
    obtain ⟨b,_⟩ := a.follow p
    exact ⟨b⟩

end Paper8.Fiber.Selection.Packing
