import Paper9.CutFew
import Paper9.CutLength

/-! §3.1. The augmenting sweeps of §2.3 can retain the original
finite set of allowed motions on the matched domain. Inverse
instructions can therefore use only their inverses or the identity. -/

open Set
open scoped Classical
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    {A B : Set X} {T : Finset G} {S : Set G} {L m : ℕ}

namespace Match
variable [ContinuousConstSMul G X] [CompactSpace X]

lemma avoid_within (ha : IsClopen A) (hb : IsClopen B) (T : Finset G) (q : ℕ) :
    ∃ M : Match G A B, M.Clean T q ∧ ∀ x ∈ M.src, M.f x ∈ T := by
  induction q with
  | zero =>
    exact ⟨⟨∅,isClopen_empty,empty_subset _,fun _ => 1,.const _,by simp,injOn_empty _⟩,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim,fun _ h => False.elim h⟩
  | succ q ih =>
    obtain ⟨M,hc,hm⟩ := ih
    obtain ⟨N,hn,hf,sw⟩ := sweep ha hb hc (Code.finalList T T q)
    have w (x) (h : x ∈ N.src) : N.f x ∈ T := by
      rcases hf x h with e | ⟨m,e⟩
      · exact e
      rw [e]
      exact hm x m
    refine ⟨N,?_,w⟩
    intro i x y hi r e hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with t|rfl
    · exact hn t r e hy
    by_contra h
    obtain ⟨s,hs,z,hz⟩ := Code.endgame w r e hy h
    exact (sw s z hz).2 hs

omit [CompactSpace X] in
lemma inverse_within (M : Match G A B) (hm : ∀ x ∈ M.src, M.f x ∈ T)
    (ht : ∀ g ∈ T, Words S L g) :
    ∃ u : X → G, IsLocallyConstant u ∧ (∀ y, Words S L (u y)) ∧
      ∀ y, M.taken y → u y • y ∈ M.src ∧ M.f (u y • y) • u y • y = y := by
  let F := insert (1:G) (T : Set G)
  let : Nonempty F := ⟨⟨_,mem_insert _ _⟩⟩
  let : Finite F := (T.finite_toSet.insert 1).to_subtype
  let p (y : X) (g : F) := g.val⁻¹ • y ∈ M.src ∧ M.f (g.val⁻¹ • y) = g.val
  have l := vector p fun g => ((test M.op).comp₂ M.lc fun b a => b ∧ a = g.val).comp_continuous
    (continuous_const_smul _)
  obtain ⟨j,hj,e⟩ := pick p l
  refine ⟨_,hj.comp (fun g => g.val⁻¹),?_,?_⟩
  · intro y
    apply Words.inv
    rcases (j y).property with h | h
    · rw [h]
      exact .one _
    exact ht _ h
  intro y h
  have a : ∃ g, p y g := by
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨⟨_,mem_insert_of_mem _ (hm x hx)⟩,by simp [p,hx]⟩
  obtain ⟨b,c⟩ := e y a
  exact ⟨b,by simp only [Function.comp_apply,c,smul_inv_smul]⟩

end Match

/-- Each forward and backward pair costs at most two original budgets. -/
lemma Packing.walk_words (p : Packing G A B (Fin m) (Fin m)) (u : X → G)
    (hp : ∀ i x, Words S L (p.step i x).1) (hu : ∀ x, Words S L (u x))
    (k : ℕ) (i : Fin m) (x : X) : Words S (k*(L+L)) (p.walk u k i x).1 := by
  induction k with
  | zero => exact .one _
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,Nat.add_assoc]
    exact (hu (p.dest u k i x)).mul ((hp (p.row u k i x) (p.pos u k i x)).mul ih)

end Paper9.Cut
