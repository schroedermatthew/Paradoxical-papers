import SubexponentialRanks.Gluing
import SubexponentialRanks.OneTest

/-! # §§4–5.3. Restriction to a Borel piece and assembly of the ranks -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

variable {X O : Type} [MeasurableSpace X] [StandardBorelSpace X] [LinearOrder O]
    {R : X → X → Prop}

def induced (R : X → X → Prop) (A : Set X) (x y : X) := R x y ∧ x ∈ A ∧ y ∈ A

omit [StandardBorelSpace X] in
theorem pass_induced (G : LocallyFinite R) {A B : Set X} (sub : A ⊆ B) {w : X → ℕ}
    (p : ∀ x ∈ A, Pass R B w x) (x : X) : Pass (induced R A) univ w x := by
  intro i l
  by_cases a : x ∈ A
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (p x a i l)
    · intro n
      exact div_nonneg (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)
    intro n
    have s : prefixes (induced R A) univ w i n x ⊆ prefixes R B w i n x := by
      rintro u ⟨z,e,r,g,k⟩
      exact ⟨z,e,fun j => (r j).1,fun j => ⟨sub (r j).2.1,(g j).2⟩,k⟩
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
      (by positivity) (add_le_add_right (Nat.cast_le.mpr
        (ncard_le_ncard s (prefixes_finite G _ _ _ _ _))) 1)) (Nat.cast_nonneg _)
  apply slow_of_le_one
  intro n
  have eq : prefixes (induced R A) univ w i n x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro u ⟨z,rfl,r,_⟩
    exact a (r 0).2.1
  simp [eq]

theorem proposition3_domain (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) {A B : Set X}
    (a : MeasurableSet A) (sub : A ⊆ B) {w : X → ℕ}
    (m : Measurable w) (p : ∀ x ∈ A, Pass R B w x) :
    (∃ v, Unbounded (induced R A) v) ∧ ∃ u, Ranks (induced R A) u := by
  have g : LocallyFinite (induced R A) :=
    ⟨G.test.and ((a.mem.comp measurable_fst).and (a.mem.comp measurable_snd)),
      fun x => (G.finite x).subset (fun _ h => h.1)⟩
  have f : LocallyFinite (flip (induced R A)) :=
    ⟨F.test.and ((a.mem.comp measurable_snd).and (a.mem.comp measurable_fst)),
      fun x => (F.finite x).subset (fun _ h => h.1)⟩
  exact proposition3 g f (fun x h => acyclic x
    (Relation.TransGen.mono (show induced R A ≤ R from fun _ _ t => t.1) x x h))
    m (pass_induced G sub p)

theorem tasks (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) {label : X → ℕ}
    (m : Measurable label) (a : ℕ → O)
    (order : ∀ x y, R x y → label x = label y ∨ a (label x) < a (label y))
    (test : ∀ i, ∃ (B : Set X) (w : X → ℕ), {x | label x = i} ⊆ B ∧ Measurable w ∧
      ((∀ x, label x = i → Pass R B w x) ∨ ∀ x, label x = i → Pass (flip R) B w x)) :
    ∃ u, Ranks R u := by
  apply glue label m a order
  intro i
  obtain ⟨B,w,s,k,p|p⟩ := test i
  · exact (proposition3_domain G F acyclic (m.eq measurable_const).setOf s k p).2
  have f : ∀ x, ¬ Relation.TransGen (flip R) x x := fun x h =>
    acyclic x (Relation.TransGen.swap (r := flip R) x x h)
  obtain ⟨u,h⟩ := (proposition3_domain F G f (m.eq measurable_const).setOf s k p).2
  have eq : induced (flip R) {x | label x = i} = flip (internal R label i) := by
    funext x y
    exact propext ⟨fun e => ⟨e.1,e.2.symm⟩,fun e => ⟨e.1,e.2.symm⟩⟩
  rw [eq] at h
  exact ⟨_,reverse_rank h⟩

#print axioms proposition3_domain
#print axioms tasks

end SubexponentialRanks
