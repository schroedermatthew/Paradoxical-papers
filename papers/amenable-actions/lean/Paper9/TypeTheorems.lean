import Paper9.TypeClopen
import Paper9.TypeOrder
import Paper9.PrintedCases

/-! §§2–3. Proposition 3 and Theorems A and B(a) for the quotient
semigroups. The representative proofs apply to every common stack.
The zero-target branch uses restriction to the first input rows. -/

open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}

def Almost (law : Law G C) :=
  ∀ a b : Monoid law, ∀ n : ℕ, 0 < n → (n+1) • a ≤ n • b → a ≤ b

def Three (law : Law G C) :=
  ∀ a b : Monoid law, (3 : ℕ) • a ≤ (2 : ℕ) • b → a ≤ b

/-- The test on types applies to any number of copies of the stacks. -/
theorem test32 {I : Type} [Finite I] {P : Set (X × I) → Prop}
    (law : Law G C) (ps : Law (G × Equiv.Perm I) P) (s : Slices C P)
    (h : Three law) : Test32 (G × Equiv.Perm I) P := by
  intro U V hu hv a b p
  by_cases pos : 0 < b
  · let u := (s U).mp hu
    let v := (s V).mp hv
    apply (packs_iff law ps s (u := u) (v := v) pos).mp
    apply h
    rw [smul_smul,smul_smul]
    exact (packs_iff law ps s (Nat.mul_pos (by decide) pos)).mpr p
  have b0 : b = 0 := Nat.eq_zero_of_not_pos pos
  subst b
  obtain ⟨q⟩ := p
  let k : Fin a ↪ Fin (3*a) := Fin.castLEEmb (by omega)
  refine ⟨⟨fun t => q.step (k t),fun t => q.read (k t),
    fun t => q.into (k t),?_⟩⟩
  intro i j x y hx hy e z
  obtain ⟨u,v⟩ := q.inj _ _ x y hx hy e z
  exact ⟨k.injective u,v⟩

section Borel
variable [MeasurableSpace X] [MeasurableConstSMul G X]

theorem borel_comparison
    (h : ∀ (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I],
      AlmostUnperforated (G × Equiv.Perm I) (MeasurableSet : Set (X × I) → Prop)) :
    Almost (measurable_law (G := G) (X := X)) := by
  intro a b n pos
  obtain ⟨I,fin,A,B,u,v,rfl,rfl⟩ := common _ a b
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have test (m k : ℕ) (hk : 0 < k) := packs_iff (measurable_law (G := G))
    measurable_law measurable_slices (u := u) (v := v) (m := m) hk
  intro p
  have pq := h I A B ((measurable_slices A).mpr u) ((measurable_slices B).mpr v)
    n pos ((test _ _ pos).mp p)
  have r := (test 1 1 (by decide)).mpr pq
  rwa [one_smul,one_smul] at r

variable [Countable G] [StandardBorelSpace X]

/-- Theorem A. The Borel type semigroup is almost unperforated. -/
theorem theoremA (a : Amenable G) : Almost (measurable_law (G := G) (X := X)) :=
  borel_comparison (Printed.theoremA a)

/-- Proposition 3 in the Borel setting. -/
theorem proposition3_borel (h : Three (measurable_law (G := G) (X := X))) :
    Almost (measurable_law (G := G) (X := X)) := by
  apply borel_comparison
  apply Printed.proposition3.1
  intro I _ _ _
  exact test32 measurable_law measurable_law measurable_slices h

/-- The remark following Proposition 3, conditional on the stated
failure of almost unperforation for the action in question. -/
theorem failure_witness (h : ¬ Almost (measurable_law (G := G) (X := X))) :
    ∃ c d : Monoid (measurable_law (G := G) (X := X)),
      (3 : ℕ) • c ≤ (2 : ℕ) • d ∧ ¬ c ≤ d := by
  by_contra k
  exact h (proposition3_borel fun c d hcd => Classical.byContradiction fun n => k ⟨c,d,hcd,n⟩)

end Borel

section Clopen
variable [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [ContinuousConstSMul G X]

/-- Theorem B(a). The clopen type semigroup is almost unperforated. -/
theorem theoremBa [Countable G] (a : Amenable G) : Almost (clopen_law (G := G) (X := X)) :=
  clopen_comparison (Printed.theoremBa a)

/-- Proposition 3 in the clopen setting. -/
theorem proposition3_clopen (h : Three (clopen_law (G := G) (X := X))) :
    Almost (clopen_law (G := G) (X := X)) := by
  apply clopen_comparison
  apply Printed.proposition3.2
  intro I _ _ _ A B a b m n p
  exact clopen_packs.mp
    (test32 clopen_law clopen_law clopen_slices h A B a b m n (clopen_packs.mpr p))

end Clopen

end Paper9.Cut.Types
