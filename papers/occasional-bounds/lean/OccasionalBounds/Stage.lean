import OccasionalBounds.Parameters

/-! # §3. Representatives computed without the next digit -/

noncomputable section
open Set Filter Function
open scoped Classical
namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X} {n : ℕ}

def change (m : ℕ) (z : X × Seq) (u : Seq) := (z.1,paste m z.2 u)

/-- Changes to a common unused tail leave all earlier decisions intact. -/
structure Stage (E : Setoid X) (n : ℕ) where
  F : Part (X × Seq)
  base : ∀ a b, F.r a b → E.r a.1 b.1
  param : ∀ a b, F.r a b → J n a.2 b.2
  fresh : ∀ a b, F.r a b → ∀ m, n ≤ m → ∀ u, F.r (change m a u) (change m b u)

namespace Stage

def start (E : Setoid X) [StandardBorelSpace X] : Stage E 0 where
  F := discrete _
  base := fun a b (e : a = b) => e ▸ E.refl _
  param := fun a b (e : a = b) => e ▸ J.refl _ _
  fresh := fun a b (e : a = b) m _ u => congrArg (fun z => change m z u) e

theorem sub (S : Stage E n) (a b) (h : S.F.r a b) : (ProductRel E).r a b :=
  ⟨S.base _ _ h, eventually_atTop.2 ⟨n,fun _ i => (S.param _ _ h).tail i⟩⟩

structure Pick (S : Stage E n) where
  p : X × Seq → X
  meas : Measurable p
  hit : ∀ z, ∃ w, S.F.r z (p z,w)
  same : ∀ a b, S.F.r a b → p a = p b
  early : ∀ z m, n ≤ m → ∀ u, p (change m z u) = p z

/-- Minimize the point coordinate. Ties between parameters cannot change it. -/
theorem pick [StandardBorelSpace X] (D : Listing E) (S : Stage E n) :
    Nonempty S.Pick := by
  obtain ⟨A⟩ := product_listed D
  obtain ⟨f,hf⟩ := MeasureTheory.exists_measurableEmbedding_real X
  let g (z : X × Seq) := f z.1
  have mg : Measurable g := hf.measurable.comp measurable_fst
  let P (i : ℕ) (z : X × Seq) := S.F.r z (A.atIndex z i) ∧
    ∀ j, S.F.r z (A.atIndex z j) → g (A.atIndex z i) ≤ g (A.atIndex z j)
  have ex (z : X × Seq) : ∃ i, P i z := by
    let T := (S.F.fin z).toFinset
    have mem (a) : a ∈ T ↔ S.F.r z a := Set.Finite.mem_toFinset _
    obtain ⟨a,ha,hmin⟩ := T.exists_min_image g ⟨z,(mem z).mpr (S.F.refl z)⟩
    obtain ⟨i,hi⟩ := A.locate (S.sub _ _ ((mem _).mp ha))
    refine ⟨i,?_⟩
    unfold P
    rw [hi]
    exact ⟨(mem _).mp ha,fun j h => hmin _ ((mem _).mpr h)⟩
  have mr (j : ℕ) : Measurable fun z => S.F.r z (A.atIndex z j) :=
    S.F.test.comp (measurable_id.prodMk (A.borel j))
  have mb (i : ℕ) : MeasurableSet {z | P i z} :=
    ((mr i).and (Measurable.forall fun j => (mr j).imp
      (measurableSet_le (mg.comp (A.borel i)) (mg.comp (A.borel j))).mem)).setOf
  let a := fun z => A.atIndex z (Nat.find (ex z))
  have ma : Measurable a := Measurable.find (f := fun i z => A.atIndex z i) (p := P)
    A.borel mb ex
  have ha (z) : S.F.r z (a z) := (Nat.find_spec (ex z)).1
  have least (z y) (hy : S.F.r z y) : g (a z) ≤ g y := by
    obtain ⟨i,rfl⟩ := A.locate (S.sub _ _ hy)
    exact (Nat.find_spec (ex z)).2 i hy
  refine ⟨⟨fun z => (a z).1,ma.fst,fun z => ⟨_,ha z⟩,?_,?_⟩⟩
  · intro x y h
    exact hf.injective (le_antisymm (least x _ (S.F.trans h (ha y)))
      (least y _ (S.F.trans (S.F.symm h) (ha x))))
  · intro x m h u
    have eq : change m (change m x u) x.2 = x := by
      refine Prod.ext rfl ?_
      funext i
      by_cases hi : i < m <;> simp [change,paste,hi]
    have b := S.fresh _ _ (ha (change m x u)) m h x.2
    rw [eq] at b
    exact hf.injective (le_antisymm (least _ (change m (a x) u) (S.fresh _ _ (ha x) m h u)) (least _ (change m (a (change m x u)) x.2) b))

end Stage
end OccasionalBounds
