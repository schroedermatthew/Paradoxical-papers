import Paper9.AFFlipExample

/-! The example following Theorem D with uncountably many stabilizers.
The additional skew maps test one digit of the first sequence at a time. -/

open Set MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.AFFlip
open Skew

/-- Add the digit at i in the first sequence to digit zero of the second. -/
def probe (i : ℕ) : Skew where
  shift := 1
  mask a j := if j = 0 then a i else 1
  support := thin_one
  thin a := by
    apply (finite_singleton 0).subset
    intro j hj
    by_contra h
    exact hj (ite_eq_right (show j ≠ 0 from h))
  cont := by
    apply continuous_pi
    intro j
    by_cases h : j = 0
    · simp only [ite_eq_left h]
      exact continuous_apply i
    simp only [ite_eq_right h]
    exact continuous_const

theorem probe_fixed (i : ℕ) (a b : A) : probe i • (a,b) = (a,b) ↔ a i = 1 := by
  change (1*a,(fun j => if j = 0 then a i else 1 : A)*b) = (a,b) ↔ _
  rw [one_mul,Prod.mk.injEq,eq_self_iff_true,true_and]
  constructor
  · intro e
    have q : (fun j => if j = 0 then a i else 1 : A) = 1 := mul_right_cancel (e.trans (one_mul b).symm)
    simpa using congrFun q 0
  intro e
  simp only [e,ite_self]
  exact one_mul _

def extended (g : Skew) := Subgroup.closure (insert g ((changes : Set Skew) ∪ range probe))

instance (g : Skew) : Countable (extended g) :=
  generated_countable _ ((changes_count.union (countable_range probe)).insert g)

theorem changes_extended (g : Skew) : changes ≤ extended g :=
  fun _ h => Subgroup.subset_closure (.inr (.inl h))

instance (g : Skew) : SMulInvariantMeasure (extended g) X (prob.prod prob) :=
  ⟨fun u S h => invariant u.val S h⟩

theorem extended_minimal (g : Skew) : MulAction.IsMinimal (extended g) X := by
  have h : generated g ≤ extended g := Subgroup.closure_mono (by
    rintro u (e | m)
    · exact .inl e
    exact .inr (.inl m))
  refine ⟨fun x => ((minimal g).dense_orbit x).mono ?_⟩
  rintro y ⟨u,rfl⟩
  exact ⟨⟨u.val,h u.property⟩,rfl⟩

theorem extended_free (g : Skew) :
    ∃ H : Subgroup (extended g), Embed.Free H X ∧
      Embed.Orbit H (X := X) = Embed.Orbit (extended g) := by
  let H := changes.subgroupOf (extended g)
  refine ⟨H,?_,?_⟩
  · apply Embed.Free.of_fixed
    intro h x e
    let t := h.val.val
    change t • x = x at e
    rw [act] at e
    have a : t.shift = 1 := mul_right_cancel ((congrArg Prod.fst e).trans (one_mul x.1).symm)
    have b : t.mask x.1 = 1 := mul_right_cancel ((congrArg Prod.snd e).trans (one_mul x.2).symm)
    exact Subtype.ext (Subtype.ext (Skew.ext a (funext fun y =>
      (show t.mask y = t.mask x.1 from h.property _ _).trans b)))
  · funext x y
    apply propext
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,rfl⟩
    rintro ⟨u,rfl⟩
    let s := change u.val.shift (u.val.mask x.1) u.val.support (u.val.thin x.1)
    have m : s ∈ changes := fun _ _ => rfl
    exact ⟨⟨⟨s,changes_extended g m⟩,m⟩,rfl⟩

def testDigit (g : Skew) (i : ℕ) : extended g :=
  ⟨probe i,Subgroup.subset_closure (.inr (.inr (mem_range_self _)))⟩

theorem testDigit_mem (g : Skew) (i : ℕ) (a b : A) :
    testDigit g i ∈ MulAction.stabilizer (extended g) (a,b) ↔ a i = 1 :=
  probe_fixed i a b

/-- A digit test separates any two distinct first coordinates. -/
theorem stabilizer_injective (g : Skew) :
    Function.Injective (fun a : A => MulAction.stabilizer (extended g) (a,(1 : A))) := by
  have bit : ∀ u : K, u = 1 ∨ u = toggle := by decide
  intro a b h
  change MulAction.stabilizer (extended g) (a,(1 : A)) =
    MulAction.stabilizer (extended g) (b,(1 : A)) at h
  funext i
  have e : a i = 1 ↔ b i = 1 := by
    rw [← testDigit_mem g i a 1,← testDigit_mem g i b 1,h]
  rcases bit (a i) with p | p
  · exact p.trans (e.mp p).symm
  rcases bit (b i) with q | q
  · exact (e.mpr q).trans q.symm
  exact p.trans q.symm

theorem many_stabilizers (g : Skew) :
    ¬ (range (MulAction.stabilizer (extended g) (α := X))).Countable := by
  intro c
  obtain ⟨f,e⟩ := c.exists_eq_range (range_nonempty _)
  let a : A := fun i => if testDigit g i ∈ f i then toggle else 1
  have m : MulAction.stabilizer (extended g) (a,(1 : A)) ∈ range f :=
    e ▸ mem_range_self _
  obtain ⟨i,hi⟩ := m
  have t := testDigit_mem g i a 1
  rw [← hi] at t
  by_cases h : testDigit g i ∈ f i
  · exact toggle_ne ((ite_eq_left h).symm.trans (t.mp h))
  exact h (t.mpr (ite_eq_right h))

theorem example4_stabilizers :
    ∃ (G Y : Type) (_ : Group G) (_ : Countable G)
      (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : Nonempty Y) (_ : PerfectSpace Y)
      (_ : TotallyDisconnectedSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
      LocallyFiniteGroup G ∧ MulAction.IsMinimal G Y ∧ ¬ Tower.Boundary G Y ∧
        ¬ (range (MulAction.stabilizer G (α := Y))).Countable ∧
        ∃ H : Subgroup G, Embed.Free H Y ∧ Embed.Orbit H (X := Y) = Embed.Orbit G := by
  obtain ⟨g,_,_,_,_,_,_,w⟩ := witness
  let : MetricSpace X := metrizableSpaceMetric X
  have c : ContinuousConstSMul (extended g) X := ⟨fun u => continuous_const_smul u.val⟩
  refine ⟨extended g,X,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,perfect_prod,inferInstance,inferInstance,inferInstance,inferInstance,c,
    locally_finite _,extended_minimal g,?_,many_stabilizers g,extended_free g⟩
  intro h
  let u : extended g := ⟨g,Subgroup.subset_closure (mem_insert g _)⟩
  exact w (h (prob.prod prob) inferInstance inferInstance u)

end Paper9.AFFlip
