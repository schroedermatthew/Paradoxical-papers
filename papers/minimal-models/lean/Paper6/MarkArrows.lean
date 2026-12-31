import Paper6.MarkGood
import Paper6.FlowGraph

/-! # From the labeled arrows of §4 to the multigraph in §5 -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction

variable {Γ B : Type} [Group Γ] {S : Finset Γ} {D : Proper S}

namespace EdgeCounts

/-- Superimpose the fixed edges and labeled arrows, adding multiplicities. -/
def combine (G H : EdgeCounts D) : EdgeCounts D where
  mult x y := G.mult x y + H.mult x y
  symm x y := by rw [G.symm,H.symm]
  loop x := by simp [G.loop,H.loop]
  short := by
    intro x y ne
    by_cases e : G.mult x y = 0
    · exact H.short (by simpa [e] using ne)
    exact G.short e

theorem combine_into (G H : EdgeCounts D) (x : Γ) (P : Set Γ) :
    (G.combine H).into x P = G.into x P + H.into x P := by
  unfold into
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp [combine,ite_add_ite]

theorem combine_bounds {G H : EdgeCounts D} {Δ d : ℕ} {η l : ℝ}
    (bg : G.Bounded Δ) (bh : H.Bounded d) (eg : G.Expands η) (eh : H.Expands l) :
    (G.combine H).Bounded (Δ+d) ∧ (G.combine H).Expands (η+l) := by
  constructor
  · intro v
    rw [combine_into]
    exact Nat.add_le_add (bg v) (bh v)
  intro U
  have h : (G.combine H).boundary U = G.boundary U + H.boundary U := by
    simp only [boundary,edges,combine_into,sum_add_distrib]
  rw [h,Nat.cast_add,add_mul]
  exact add_le_add (eg U) (eh U)

end EdgeCounts

namespace Flow.Graph
variable [TopologicalSpace B] [MulAction Γ B] {n ℓ : ℕ} (A : Graph Γ B n ℓ)
  (step : ∀ s ∈ A.T, s⁻¹ ∈ S) (b : B)

theorem end_short (D : Proper S) (x : Γ) (i : Fin n) (hs : ∀ s ∈ A.T, s⁻¹ ∈ S) :
    D.d x (A.endAt b x i) ≤ 1 :=
  D.step x _ (hs _ (A.mem i _))

def multiplicity (x y : Γ) : ℕ :=
  ((univ : Finset (Fin n)).filter fun i => A.endAt b x i = y).card

theorem mult_short (D : Proper S) {x y : Γ} (h : A.multiplicity b x y ≠ 0)
    (hs : ∀ s ∈ A.T, s⁻¹ ∈ S) : D.d x y ≤ 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  rw [← (mem_filter.mp hi).2]
  exact A.end_short b D x i hs

def arrowCounts (D : Proper S) (hs : ∀ s ∈ A.T, s⁻¹ ∈ S) : EdgeCounts D where
  mult x y := if x = y then 0 else A.multiplicity b x y + A.multiplicity b y x
  symm x y := by simp only [eq_comm (a := x) (b := y),add_comm]
  loop x := by simp
  short := by
    intro x y ne
    by_cases e : A.multiplicity b x y = 0
    · rw [D.symm]
      apply A.mult_short b D _ hs
      intro h
      simp [e,h] at ne
    exact A.mult_short b D e hs

theorem outgoing_count (D : Proper S) (x : Γ) (P : Set Γ) (hs : ∀ s ∈ A.T, s⁻¹ ∈ S) :
    ∑ y ∈ (D.finite x 1).toFinset.filter (· ∈ P), A.multiplicity b x y =
      (univ.filter fun i => A.endAt b x i ∈ P).card := by
  unfold multiplicity
  refine (sum_card_fiberwise_eq_card_filter univ _ (A.endAt b x)).trans ?_
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right ((Set.Finite.mem_toFinset _).mpr (A.end_short b D x i hs))

theorem incoming_count (x : Γ) (F : Finset Γ) :
    ∑ y ∈ F, A.multiplicity b y x ≤ ℓ := by
  let U := (F ×ˢ (univ : Finset (Fin n))).filter fun p => A.endAt b p.1 p.2 = x
  have e : U.card = ∑ y ∈ F, A.multiplicity b y x := by
    let T := fun y => (univ.filter fun i => A.endAt b y i = x).image (fun i => (y,i))
    have eq : U = F.biUnion T := by ext ⟨y,i⟩; simp [T,U]
    have dis : (F : Set Γ).PairwiseDisjoint T := by
      intro y _ z _ ne
      refine Finset.disjoint_left.mpr fun p hp hq => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,e⟩ := mem_image.mp hq
      exact ne (Prod.mk.inj e).1.symm
    rw [eq,card_biUnion dis]
    exact sum_congr rfl fun _ _ => card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)
  let f := fun p : Γ × Fin n => A.tag p.2 (p.1⁻¹ • b)
  have hi : Set.InjOn f (U : Set (Γ × Fin n)) := by
    intro p hp q hq h
    obtain ⟨h1,h2⟩ := A.inj b p.1 q.1 p.2 q.2 h
      (((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm)
    exact Prod.ext h1 h2
  rw [← e]
  simpa using card_le_card_of_injOn f (fun _ _ => mem_univ _) hi

theorem arrow_bounds (D : Proper S) (hs : ∀ s ∈ A.T, s⁻¹ ∈ S) :
    (A.arrowCounts b D hs).Bounded (n+ℓ) ∧
    (A.arrowCounts b D hs).Expands ((n-ℓ : ℕ) : ℝ) := by
  constructor
  · intro x
    let F := (D.finite x 1).toFinset
    have out : ∑ y ∈ F, A.multiplicity b x y = n := by
      simpa [F] using A.outgoing_count b D x Set.univ hs
    refine le_trans ?_ (Nat.add_le_add out.le (A.incoming_count b x F))
    rw [← sum_add_distrib]
    unfold EdgeCounts.into
    apply sum_le_sum
    intro y _
    simp only [arrowCounts,Set.mem_univ,ite_true]
    split <;> simp
  intro U
  have h (x : Γ) (hx : x ∈ U) :
      (univ.filter fun i => A.endAt b x i ∉ U).card ≤
        (A.arrowCounts b D hs).into x (↑U : Set Γ)ᶜ := by
    have le (P : Set Γ) (hp : x ∉ P) :
        (univ.filter fun i => A.endAt b x i ∈ P).card ≤ (A.arrowCounts b D hs).into x P := by
      rw [← A.outgoing_count b D x P hs,sum_filter]
      unfold EdgeCounts.into
      apply sum_le_sum
      intro y _
      by_cases xy : x = y
      · subst y
        simp [hp]
      by_cases hy : y ∈ P <;> simp [arrowCounts,xy,hy]
    refine le_trans ?_ (le (↑U : Set Γ)ᶜ (fun h => h hx))
    apply card_le_card
    intro i hi
    simp only [mem_filter] at hi ⊢
    exact hi
  have eq : ((U ×ˢ (univ : Finset (Fin n))).filter
      fun e => A.endAt b e.1 e.2 ∉ U).card =
      ∑ x ∈ U, (univ.filter fun i => A.endAt b x i ∉ U).card := by
    simp only [card_filter,Finset.sum_product]
  have lo := A.expansion b U
  rw [eq,mul_comm] at lo
  change _ ≤ ((∑ x ∈ U, (A.arrowCounts b D hs).into x (↑U : Set Γ)ᶜ : ℕ) : ℝ)
  exact_mod_cast lo.trans (sum_le_sum h)

end Flow.Graph
end Paper6
