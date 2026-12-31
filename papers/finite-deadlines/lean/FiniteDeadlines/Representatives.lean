import FiniteDeadlines.Translation
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # §4.3. One Borel representative per old finite class -/

open MeasureTheory MulAction
open scoped Classical
namespace FiniteDeadlines

variable {G X : Type*} [Group G] [MulAction G X] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Minimize a fixed injective real code in each class. Only the search
for that point depends on the starting vertex. -/
theorem representatives (H : Setoid X)
    (test : Measurable fun z : X × X => H z.1 z.2) (fin : ∀ x, (cell H x).Finite)
    (sub : ∀ ⦃x y⦄, H x y → orbitRel G X x y) :
    ∃ f : X → X, Measurable f ∧ (∀ x, H x (f x)) ∧ (∀ ⦃x y⦄, H x y → f x = f y) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat G
  let val := embeddingReal X
  have mv : Measurable val := measurable_embeddingReal X
  let P (x : X) (n : ℕ) := H x (a n • x) ∧
    ∀ g : G, H x (g • x) → val (a n • x) ≤ val (g • x)
  have ex (x : X) : ∃ n, P x n := by
    let A := (fin x).toFinset
    have mem (y) : y ∈ A ↔ H x y := Set.Finite.mem_toFinset _
    obtain ⟨y,hy,min⟩ := A.exists_min_image val ⟨x,(mem _).mpr (H.refl x)⟩
    obtain ⟨g,e⟩ := sub (H.symm ((mem y).mp hy))
    obtain ⟨n,rfl⟩ := ha g
    change a n • x = y at e
    exact ⟨n,by unfold P; rw [e]; exact ⟨(mem y).mp hy,fun _ h => min _ ((mem _).mpr h)⟩⟩
  have ok (g : G) : Measurable fun x => H x (g • x) :=
    test.comp (measurable_id.prodMk (measurable_const_smul g))
  have index : Measurable fun x => Nat.find (ex x) := by
    apply measurable_find ex
    intro n
    exact ((ok (a n)).and (Measurable.forall fun g : G => (ok g).imp
      (measurableSet_le (mv.comp (measurable_const_smul (a n)))
        (mv.comp (measurable_const_smul g))).mem)).setOf
  let f (x : X) := a (Nat.find (ex x)) • x
  have hit (x) : H x (f x) := (Nat.find_spec (ex x)).1
  have least (x y : X) (h : H x y) : val (f x) ≤ val y := by
    obtain ⟨g,rfl⟩ := sub (H.symm h)
    exact (Nat.find_spec (ex x)).2 g h
  refine ⟨f,vary (f := fun n x => a n • x) index (fun n => measurable_const_smul _),hit,?_⟩
  intro x y h
  exact (measurableEmbedding_embeddingReal X).injective (le_antisymm
    (least x _ (H.trans h (hit y))) (least y _ (H.trans (H.symm h) (hit x))))

end FiniteDeadlines
