import Paper1.NoSides
import Paper1.Copies
import Paper1.Split

/-!
# Paper 1: examples for Definition 1.1 and Sections 8.1 and 8.5

The two-vertex graph distinguishes the two successive cutoffs. The examples in Section 8
instantiate the tagged neighbor count and the triangle criterion with the choices in the text.
-/

namespace Paper1

namespace CutoffExample

abbrev G : SimpleGraph Bool := ⊤

private theorem conn (S : Finset Bool) (hn : false ∈ S) : (G.induce (S : Set Bool)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨false, hn⟩, ?_⟩
  rintro ⟨x, hx⟩
  cases x
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (G := G.induce _) (show G.Adj false true from by simp [G])

/-- Definition 1.1. With cutoff three, the two-vertex graph has only ordinary tests. -/
theorem small_exempt : T G (1 / 3) 3 := by
  have hm : IsMatchingOn G Set.univ Bool.not :=
    ⟨fun _ _ => Set.mem_univ _, fun b _ => by cases b <;> simp [G], fun b _ => by simp⟩
  intro S C hC
  refine ⟨hm.tutte S C (fun _ _ => Set.mem_univ _) hC, ?_⟩
  intro _ ht
  have h : (testSet S C).card ≤ 2 := by
    simpa using Finset.card_le_univ (testSet S C)
  omega

/-- Definition 1.1. With cutoff two, the test on both endpoints has zero surplus. -/
theorem at_boundary : ¬ T G (1 / 3) 2 := by
  have hC : IsOddComp G Set.univ {true} {false} := by
    refine ⟨by decide, fun _ _ => Set.mem_univ _, by decide, conn _ (by simp), ?_⟩
    intro _ _ y _ _
    cases y <;> simp
  have eq : testSet {true} {{false}} = ({true, false} : Finset Bool) := by
    ext b
    cases b <;> simp [mem_testSet]
  intro h
  have bad := (h {true} {{false}} (by simpa using hC)).2
  rw [eq] at bad
  have impossible := bad (conn _ (by simp)) (by decide)
  norm_num at impossible

end CutoffExample

open scoped Pointwise

/-- Section 8.1. The same set on both target sheets requires twice as many sources. -/
theorem two_requests {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {S : Finset Γ} (h1 : (1 : Γ) ∈ S)
    [DecidableEq X] (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hs : ∀ F : Finset X, 4 * F.card ≤ (S • F).card)
    (E : Finset X) : ∃ F : Finset (Sheet Bool × X),
      (∀ p, p ∈ F ↔ ∃ j : Bool, p.1 = Sheet.target j ∧ p.2 ∈ E) ∧
      F.card = 2 * E.card ∧
      ∀ Y : Finset (Sheet Bool × X), (∀ x ∈ F, ∀ y, (copyGraph Bool S).Adj x y → y ∈ Y) →
        4 * E.card ≤ Y.card := by
  classical
  let t : Bool × X → Sheet Bool × X := fun p => (Sheet.target p.1, p.2)
  have ht : Function.Injective t := fun _ _ he => Prod.ext (Sheet.target_inj (congrArg Prod.fst he))
    (congrArg (fun p : Sheet Bool × X => p.2) he)
  let F := ((Finset.univ : Finset Bool) ×ˢ E).image t
  have hcard : F.card = 2 * E.card := by
    simp [F, Finset.card_image_of_injective _ ht]
  refine ⟨F, ?_, hcard, ?_⟩
  · rintro ⟨x, y⟩
    constructor
    · intro hp
      obtain ⟨⟨j, z⟩, hj, he⟩ := Finset.mem_image.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (Sheet.target j, z) = (x, y) from he)
      exact ⟨j, rfl, (Finset.mem_product.mp hj).2⟩
    · rintro ⟨j, hj, hy⟩
      exact Finset.mem_image.mpr ⟨(j, y), Finset.mem_product.mpr ⟨Finset.mem_univ j, hy⟩, Prod.ext hj.symm rfl⟩
  · intro Y hY
    have h := hallOn_copyGraph (J := Bool) h1 (by decide)
      (X := X) (by simpa using expansion_inv hinv hs) F Y (fun _ _ => trivial) (fun x hx y _ => hY x hx y)
    rw [hcard] at h
    push_cast at h
    have h' : (4 : ℝ) * E.card ≤ Y.card := by linarith
    exact_mod_cast h'

/-- Section 8.5. With the six specified moves the free group graph contains a triangle. -/
theorem free_triangle :
    let a : FreeGroup Bool := FreeGroup.of true
    let b : FreeGroup Bool := FreeGroup.of false
    let S : Finset (FreeGroup Bool) := {a, b, a * b, a⁻¹, b⁻¹, (a * b)⁻¹}
    (generatorGraph (FreeGroup Bool) S).Adj 1 b ∧
    (generatorGraph (FreeGroup Bool) S).Adj b (a * b) ∧
    (generatorGraph (FreeGroup Bool) S).Adj 1 (a * b) := by
  intro a b S
  have ha : a ≠ 1 := FreeGroup.of_ne_one true
  have hb : b ≠ 1 := FreeGroup.of_ne_one false
  have hab : a * b ≠ 1 := by
    intro h
    have hx := congrArg (FreeGroup.lift fun _ : Bool => Multiplicative.ofAdd (1 : ℤ)) h
    simp only [a, b, map_mul, FreeGroup.lift_apply_of, map_one] at hx
    have hy := congrArg Multiplicative.toAdd hx
    norm_num at hy
  refine triangle85 ?_ (by simp [S]) (by simp [S]) (by simp [S])
  have hai := inv_ne_one.mpr ha
  have hbi := inv_ne_one.mpr hb
  have habi := inv_ne_one.mpr hab
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  tauto

end Paper1
