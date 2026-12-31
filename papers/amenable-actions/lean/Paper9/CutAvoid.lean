import Paper9.CutCodes

/-! §2.3. Eliminate all augmenting walks with fewer than q backward steps. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} [ContinuousConstSMul G X] [CompactSpace X]

namespace Match
variable {T : Finset G} {d : ℕ} {M : Match G A B}

theorem improve (ha : IsClopen A) (hb : IsClopen B) (hc : M.Clean T d) :
    ∃ N : Match G A B, N.Clean T (d+1) := by
  let W := T ∪ M.lc.range_finite.toFinset
  obtain ⟨N,hn,hf,sw⟩ := sweep ha hb hc (Code.finalList T W d)
  have w (x) (h : x ∈ N.src) : N.f x ∈ W := by
    rcases hf x h with e | ⟨_,e⟩
    · exact Finset.mem_union_left _ e
    rw [e]
    exact Finset.mem_union_right _ (M.lc.range_finite.mem_toFinset.mpr (mem_range_self _))
  refine ⟨N,?_⟩
  intro i x y hi r e hy
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with t|rfl
  · exact hn t r e hy
  by_contra h
  obtain ⟨s,hs,z,hz⟩ := Code.endgame w r e hy h
  exact (sw s z hz).2 hs

theorem avoid (ha : IsClopen A) (hb : IsClopen B) (T : Finset G) (q : ℕ) :
    ∃ M : Match G A B, M.Clean T q := by
  induction q with
  | zero =>
    exact ⟨⟨∅,isClopen_empty,empty_subset _,fun _ => 1,.const _,by simp,injOn_empty _⟩,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ q ih =>
    obtain ⟨M,h⟩ := ih
    exact improve ha hb h

theorem inverse (M : Match G A B) :
    ∃ u : X → G, IsLocallyConstant u ∧
      ∀ y, M.taken y → u y • y ∈ M.src ∧ M.f (u y • y) • u y • y = y := by
  let F := insert (1:G) (range M.f)
  let : Nonempty F := ⟨⟨_,mem_insert _ _⟩⟩
  let : Finite F := (M.lc.range_finite.insert 1).to_subtype
  let p (y : X) (g : F) := g.val⁻¹ • y ∈ M.src ∧ M.f (g.val⁻¹ • y) = g.val
  have l := vector p fun g => ((test M.op).comp₂ M.lc fun b a => b ∧ a = g.val).comp_continuous
    (continuous_const_smul _)
  obtain ⟨j,hj,e⟩ := pick p l
  refine ⟨_,hj.comp (fun g => g.val⁻¹),?_⟩
  intro y h
  have a : ∃ g, p y g := by
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨⟨_,mem_insert_of_mem _ (mem_range_self x)⟩,by simp [p,hx]⟩
  obtain ⟨b,c⟩ := e y a
  exact ⟨b,by simp only [Function.comp_apply,c,smul_inv_smul]⟩

end Match
end Paper9.Cut
