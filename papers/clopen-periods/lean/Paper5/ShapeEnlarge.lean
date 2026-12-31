import Paper5.ShapeGrow
import Paper5.ShapeLists

/-!
# Enlarging a shape and obtaining the local covering assertion (31)

The induction removes the largest scale first. The distance estimate
on the resulting set is carried through the entire induction to justify
the estimate used when a lower scale is inserted.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset
variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J : ℕ → Shape G} {M : ℕ → Set G} {n : ℕ} {C l η l₀ : ℝ}

theorem loss_nonneg (hr : Ready D J C l n) : 0 ≤ loss J n :=
  Finset.sum_nonneg fun j hj => (hr.pos j (mem_range.mp hj)).le

/-- Descending enlargement, starting from a good seed A. -/
theorem enlarge (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hC : 0 ≤ C)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U)
    (hr : Ready D J C l n) (hm : Marked D J M n)
    (hl : l₀ < C * η) (hd : loss J n < l₀) (A : Finset G) (ha : Good S C l₀ A) :
    ∃ (B : Finset G) (Λ : Finset (Mark G)),
      A ⊆ B ∧ Good S C (l₀ - loss J n) B ∧
      (∀ x ∈ B, ∃ u ∈ A, D.d x u ≤ Q J n) ∧
      ListOK J n B Λ ∧ (∀ g i, (g,i) ∈ Λ → g ∈ M i) ∧ Covered D J n B Λ := by
  induction n generalizing A l₀ with
  | zero =>
    exact ⟨A,∅,le_rfl,by simpa [loss],fun x hx => ⟨x,hx,by simp [Q,D.self]⟩,
      by simp [ListOK], by simp,by simp [Covered]⟩
  | succ n ih =>
    have hr' := hr.prefix (Nat.le_succ n)
    have ed : loss J (n+1) = loss J n + (J n).δ := sum_range_succ _ _
    rw [ed] at hd ⊢
    have hδ := hr.pos n (Nat.lt_succ_self _)
    obtain ⟨R,P,hA,hR,hP,hg,hclose,hcover⟩ := enlarge_one hsym hC hl hexp hr hm
      (Nat.lt_succ_self n) (by linarith [loss_nonneg hr']) A ha
    obtain ⟨B,L,hB,good,near,ok,mem,cov⟩ := ih hr' (hm.prefix (Nat.le_succ n))
      (by linarith : l₀ - (J n).δ < C * η) (by linarith) R hR
    obtain ⟨lists,wit⟩ := add_ok hr hm ok mem (fun g e => ((hP g).mp e).1)
      (fun g e => (hg g e).trans hB)
    refine ⟨B,addMarks J n P L,hA.trans hB,?_,?_,lists,wit,?_⟩
    · rw [show l₀ - (loss J n + (J n).δ) = l₀ - (J n).δ - loss J n by ring]
      exact good
    · intro x hx
      obtain ⟨u,hu,he⟩ := near x hx
      obtain ⟨v,hv,hv'⟩ := hclose u hu
      refine ⟨v,hv,?_⟩
      rw [Q,sum_range_succ]
      exact (D.triangle _ u _).trans (Nat.add_le_add he hv')
    · intro j hj v x hx h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · obtain ⟨g,e,he⟩ := cov j lt v x hx h
        exact ⟨g,mem_union_left _ e,he⟩
      obtain ⟨u,hu,e⟩ := near x hx
      obtain ⟨g,hg,hv⟩ := hcover v u hu ((D.triangle _ x _).trans (Nat.add_le_add h e))
      exact ⟨g,mem_union_right _ (mem_biUnion.mpr
        ⟨g,hg,mem_insert_self _ _⟩),hv⟩

/-- Section 12.2, including (31). Every listed mark is copied from the
given witness. The seed can contain any prescribed finite pattern. -/
theorem new_shape (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hC : 0 ≤ C)
    (hexp : ∀ U : Finset G, η * U.card ≤ boundary S U)
    (hr : Ready D J C l n) (hm : Marked D J M n)
    (hl : l₀ < C * η) (hp : 0 < l) (hd : l + loss J n ≤ l₀) (N : Finset G) :
    ∃ (B : Finset G) (Λ : Finset (Mark G)), 1 ∈ B ∧ N ⊆ B ∧ Good S C l B ∧
      ListOK J n B Λ ∧ (∀ g i, (g,i) ∈ Λ → g ∈ M i) ∧ Covered D J n B Λ := by
  obtain ⟨A,hA,hg⟩ := good_superset hsym hC hl hexp (insert 1 N)
  obtain ⟨B,L,sub,good,_,ok,wit,cov⟩ := enlarge hsym hC hexp hr hm hl (by linarith) A hg
  exact ⟨B,L,sub (hA (mem_insert_self _ _)),fun _ h => sub (hA (mem_insert_of_mem h)),
    good.weaken (by linarith),ok,wit,cov⟩

end Paper5.Reduction.Shapes
