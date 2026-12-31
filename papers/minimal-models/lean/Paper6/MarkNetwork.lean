import Paper6.MarkProtected
import Paper6.FlowCuts

/-!
# The cuts in §§5 and 9 count the same edges

Grouping outgoing traversals by their endpoints gives the symmetric
multiplicities used in Lemma 1. The protected-set inequality of (14)
then implies the strict capacity bound needed in (23).
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Paper5.Reduction

variable {Γ E : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  (A : Network Γ E)
  (short : ∀ e, D.d (A.src e) (A.dst e) ≤ 1)

def counts : EdgeCounts D where
  mult x y := if x = y then 0 else ((A.out x).filter fun e => A.dst e = y).card
  symm x y := by
    have flip {x y : Γ} (e : E)
        (h : e ∈ (A.out x).filter fun e => A.dst e = y) :
        A.rev e ∈ (A.out y).filter fun e => A.dst e = x := by
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(A.mem _ _).mpr h2,(A.reverse e).trans ((A.mem _ _).mp h1)⟩
    by_cases e : x = y
    · subst y
      rfl
    simp only [e,Ne.symm e,ite_false]
    exact card_nbij' A.rev A.rev (fun {_} h => flip _ h) (fun {_} h => flip _ h)
      (fun _ _ => A.invol _) (fun _ _ => A.invol _)
  loop x := by simp
  short := by
    intro x y h
    split at h
    · contradiction
    obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    rw [← h2,← (A.mem _ _).mp h1]
    exact short e

theorem into_counts (x : Γ) (P : Set Γ) (hx : x ∉ P) :
    (A.counts short).into x P = ((A.out x).filter fun e => A.dst e ∈ P).card := by
  let B := (D.finite x 1).toFinset.filter (· ∈ P)
  trans ∑ y ∈ B, ((A.out x).filter fun e => A.dst e = y).card
  · unfold B
    rw [sum_filter]
    unfold EdgeCounts.into
    apply sum_congr rfl
    intro y _
    by_cases e : x = y
    · subst y
      simp [hx]
    simp [counts,e]
  refine (sum_card_fiberwise_eq_card_filter (A.out x) B A.dst).trans ?_
  congr 1
  ext e
  simp only [mem_filter]
  refine and_congr_right fun h => ?_
  have le := short e
  rw [(A.mem _ _).mp h] at le
  exact (mem_filter.trans (and_iff_right ((Set.Finite.mem_toFinset _).mpr le)))

theorem bounded_counts {Δ : ℕ} (hd : ∀ x, (A.out x).card ≤ Δ) :
    (A.counts short).Bounded Δ := by
  have bound (x : Γ) (P : Set Γ) (hx : x ∉ P) : (A.counts short).into x P ≤ Δ := by
    rw [A.into_counts short x P hx]
    exact (card_filter_le _ _).trans (hd x)
  intro x
  refine le_trans ?_ (bound x {x}ᶜ (by simp))
  apply le_of_eq
  apply EdgeCounts.into_congr
  intro y h
  have ne : y ≠ x := fun e => h (e.symm ▸ (A.counts short).loop x)
  simp [ne]

theorem edge_counts (U : Finset Γ) (P : Set Γ) (hu : ∀ x ∈ U, x ∉ P) :
    (A.counts short).edges U P = ((A.boundary U).filter fun e => A.dst e ∈ P).card := by
  let F := fun x => (A.out x).filter fun e => A.dst e ∈ P
  have eq : (A.boundary U).filter (fun e => A.dst e ∈ P) = U.biUnion F := by
    ext e
    simp only [mem_filter,mem_boundary,mem_biUnion,F,A.mem]
    refine ⟨fun h => ⟨_,h.1.1,rfl,h.2⟩,?_⟩
    rintro ⟨_,hs,rfl,h⟩
    exact ⟨⟨hs,fun h' => hu _ h' h⟩,h⟩
  have dis : (U : Set Γ).PairwiseDisjoint F := by
    intro x _ y _ ne
    refine Finset.disjoint_left.mpr fun e h k => ?_
    exact ne (((A.mem _ _).mp (mem_filter.mp h).1).symm.trans ((A.mem _ _).mp (mem_filter.mp k).1))
  rw [eq,card_biUnion dis]
  exact sum_congr rfl fun x hx => A.into_counts short x P (hu x hx)

theorem boundary_counts (U : Finset Γ) :
    (A.counts short).boundary U = (A.boundary U).card := by
  unfold EdgeCounts.boundary
  rw [A.edge_counts short U (↑U : Set Γ)ᶜ (fun _ hx h => h hx)]
  have same (P : Set Γ) (hp : ∀ e ∈ A.boundary U, A.dst e ∈ P) :
      ((A.boundary U).filter fun e => A.dst e ∈ P) = A.boundary U := by
    ext e
    exact mem_filter.trans (and_iff_left_of_imp (hp e))
  exact congrArg Finset.card (same _ fun e he => ((A.mem_boundary U e).mp he).2)

theorem expansion_counts {η : ℝ} (hex : ∀ U, η * (U : Finset Γ).card ≤ (A.boundary U).card) :
    (A.counts short).Expands η := by
  intro U
  rw [A.boundary_counts]
  exact hex U

/-- In Case I, k ≤ C and λ' > 3 give the strict inequality in (23). -/
theorem expands_of_good {P : Set Γ} {l : ℝ} (h : (A.counts short).Good l P)
    (hl : 1 < l) {C k : ℤ} (hc : 0 < C) (hk : |k| ≤ C) : A.expands C k P := by
  intro U hn hu
  have hU := h U hu
  rw [A.boundary_counts,A.edge_counts _ _ _ hu] at hU
  have pos : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hn
  have lt := lt_of_lt_of_le (lt_mul_of_one_lt_left pos hl) hU
  have cut : (U.card : ℤ) < (A.boundary U).card -
      2 * ((A.boundary U).filter fun e => A.dst e ∈ P).card := by exact_mod_cast lt
  exact (mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg _)).trans_lt
    (by rw [mul_comm (U.card : ℤ) C]; exact mul_lt_mul_of_pos_left cut hc)

end Paper6.Flow.Network
