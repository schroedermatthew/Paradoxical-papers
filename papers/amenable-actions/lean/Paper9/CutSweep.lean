import Paper9.CutFlip

/-! §2.3. A finite sweep of all path codes of a given length. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} [ContinuousConstSMul G X] [CompactSpace X]

namespace Match
variable {T : Finset G} {d : ℕ} {M N : Match G A B}

lemma sweep_one (ha : IsClopen A) (hb : IsClopen B) (hc : M.Clean T d) (s : Code G) :
    ∃ N : Match G A B, Change T M N ∧ ∀ x, ¬ s.Active N T d x := by
  let P (y : X) (i : Fin (d+1)) := s.Active M T d ((s.a i)⁻¹ • y)
  have l := vector P fun i => (Code.domain ha hb s M T d).comp_continuous (continuous_const_smul _)
  obtain ⟨j,hj,sel⟩ := pick P l
  let D := {y | ∃ i, P y i}
  have op : IsClopen D := closed_test (l.comp (fun t => ∃ i, t i))
  apply Code.flip hc D op (fun y => s.fwd (j y)) (hj.comp (fun i => s.fwd i))
  · intro y hy
    exact ⟨_,_,sel y hy,Nat.le_of_lt_succ (j y).isLt,smul_inv_smul _ _,rfl⟩
  intro x hx i hi
  let y := s.l x i
  have e : y ∈ D := ⟨⟨i,Nat.lt_succ_of_le hi⟩,by simpa [P,y,Code.l] using hx⟩
  have t := Code.left_index hc hx (sel y e) hi (Nat.le_of_lt_succ (j y).isLt)
    (smul_inv_smul _ y).symm
  exact ⟨e,congrArg s.fwd t.symm⟩

lemma sweep (ha : IsClopen A) (hb : IsClopen B) (hc : M.Clean T d) (S : Finset (Code G)) :
    ∃ N : Match G A B, N.Clean T d ∧
      (∀ x ∈ N.src, N.f x ∈ T ∨ (x ∈ M.src ∧ N.f x = M.f x)) ∧
      ∀ (s : Code G) (x : X), s.Active N T d x → s.Active M T d x ∧ s ∉ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M,hc,fun _ h => Or.inr ⟨h,rfl⟩,fun _ _ h => ⟨h,Finset.notMem_empty _⟩⟩
  | @insert s S _ ih =>
    obtain ⟨L,c,hg,a⟩ := ih
    obtain ⟨N,u,kill⟩ := sweep_one ha hb c s
    refine ⟨N,u.clean c,?_,?_⟩
    · intro x hx
      rcases u.label x hx with l|⟨h,e⟩
      · exact Or.inl l
      rw [e]
      exact hg _ h
    intro t x h
    obtain ⟨b,f⟩ := a t x (Code.old u c h)
    exact ⟨b,fun e => (Finset.mem_insert.mp e).elim (fun eq => kill x (eq ▸ h)) f⟩

end Match
end Paper9.Cut
