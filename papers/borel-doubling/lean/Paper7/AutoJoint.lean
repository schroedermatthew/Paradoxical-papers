import Paper7.AutoTheorem
import Paper7.OrderActions

/-!
# Paper 7, §§8.4 and 9. Theorem B(c) in graph distances

Use one common move family for the four-step automorphism, the six-step
lists and the ten-step cycles for every length. From the finite step proofs
we recover actual walks in the orbit graph, including for a nongenerating
family and an action with stabilizers.
-/

noncomputable section
open Classical Function Filter

namespace Paper7.Auto
open Pairing Paper7.Ordering

variable {G X I : Type} [Group G] [MulAction G X] {n : ℕ}

/-- Distance with a certificate of reachability. -/
def Within (Γ : SimpleGraph X) (n : ℕ) (x y : X) : Prop :=
  Γ.Reachable x y ∧ Γ.dist x y ≤ n

theorem generator_walk (s : I → G) {x y : X} (h : Steps (Generator s) n x y) :
    ∃ p : (orbitGraph s).Walk x y, p.length ≤ n := by
  induction h with
  | stay => exact ⟨.nil,le_rfl⟩
  | @edge x y he =>
    by_cases h : x = y
    · subst y; exact ⟨.nil,by simp⟩
    obtain ⟨i,hi⟩ := he
    have hxy : (orbitGraph s).Adj x y := ⟨h,i,Or.inl hi⟩
    exact ⟨.cons hxy .nil,by simp⟩
  | rev _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p.reverse,by simpa using hp⟩
  | join _ _ h ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p.append q,by rw [SimpleGraph.Walk.length_append]; exact (Nat.add_le_add hp hq).trans h⟩

theorem within_of_steps {s : I → G} {x y : X} (h : Steps (Generator s) n x y) :
    Within (orbitGraph s) n x y := by
  obtain ⟨p,hp⟩ := generator_walk s h
  exact ⟨⟨p⟩,(SimpleGraph.dist_le p).trans hp⟩

variable [MeasurableSpace X]

/-- Ordered Borel partitions and permutations with prescribed period.
The last clause is the separate §8.4 diameter conclusion. -/
def FiniteOrders (Γ : SimpleGraph X) : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∃ L : Rows X k, ∀ x (i j : Fin k), i.val + 1 = j.val →
      Within Γ 6 (L.row x i) (L.row x j)) ∧
    (∃ σ : X ≃ᵐ X, (∀ x, minimalPeriod (⇑σ) x = k) ∧ ∀ x, Within Γ 10 x (σ x)) ∧
    (∃ L : Rows X k, ∀ x i j, Within Γ (2 * (k-1)) (L.row x i) (L.row x j))

theorem finiteOrders_of_divisions {s : I → G}
    (h : Divisions (Generator s (X := X))) : FiniteOrders (orbitGraph s (X := X)) := by
  intro k hk
  obtain ⟨⟨L,hL⟩,⟨σ,hp,hσ⟩,⟨B,hB⟩⟩ := h k hk
  exact ⟨⟨L,fun x i j e => within_of_steps (hL.one x i j e)⟩,
    ⟨σ,hp,fun x => within_of_steps (hσ x)⟩,⟨B,fun x i j => within_of_steps (hB x i j)⟩⟩

variable [TopologicalSpace X] [BorelSpace X] [ContinuousConstSMul G X]
    [CompactSpace X] [T2Space X] [Nonempty X]

/-- Theorem B(c), with the same fixed alphabet for all three conclusions. -/
theorem theoremB_c [Fintype I] (s : I → G) (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G X) :
    (∃ F : X ≃ᵐ X, FourStep s F) ∧ FiniteOrders (orbitGraph s (X := X)) :=
  ⟨theoremB_c_automorphism s hgen no,
    finiteOrders_of_divisions (theoremB_c_lists s hgen no)⟩

/-- Theorem B(c) with a prescribed finite symmetric generating set. -/
theorem theoremB_c_finset (no : ¬ Flow.HasProbability G X) (S : Finset G)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    (∃ F : X ≃ᵐ X, FourStep (fun i : S => i.val) F) ∧
      FiniteOrders (orbitGraph (X := X) (fun i : S => i.val)) :=
  theoremB_c _ (generator_words S hs hg) no

end Paper7.Auto

