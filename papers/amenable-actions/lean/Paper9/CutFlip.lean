import Paper9.CutCode

/-! §2.3. Flip every shortest path having a fixed code. Distinct starting points with this code give disjoint paths. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

namespace Match.Code
variable {T : Finset G} {d : ℕ} {M : Match G A B} {s : Code G} {x y : X} {i j : ℕ}

lemma left_index (hc : M.Clean T d) (hx : s.Active M T d x) (hy : s.Active M T d y)
    (hi : i ≤ d) (hj : j ≤ d) (eq : s.l x i = s.l y j) : i = j :=
  le_antisymm ((path hx).minimal hc hi (eq.symm ▸ (path hy).reach _ hj))
    ((path hy).minimal hc hj (eq ▸ (path hx).reach _ hi))

lemma right_index (hc : M.Clean T d) (hx : s.Active M T d x) (hy : s.Active M T d y)
    (hi : i ≤ d) (hj : j ≤ d) (eq : s.r x i = s.r y j) : i = j :=
  le_antisymm ((path hx).minimalRight hc hi ((path hy).reach j hj)
    (eq.symm ▸ ((path hy).fwd j hj).1))
    ((path hy).minimalRight hc hj ((path hx).reach i hi)
    (eq ▸ ((path hx).fwd i hi).1))

lemma before (hx : s.Active M T d x) (hi : i ≤ d) (hy : y ∈ M.src)
    (eq : M.f y • y = s.r x i) :
    ∃ j ≤ d, s.l x j = y := by
  rcases hi.eq_or_lt with rfl|h
  · exact ((path hx).stop ⟨y,hy,eq⟩).elim
  obtain ⟨a,b⟩ := (path hx).back _ h
  exact ⟨_,h,M.inj a hy (b.trans eq.symm)⟩

theorem flip (hc : M.Clean T d) (D : Set X) (hd : IsClopen D) (u : X → G)
    (hu : IsLocallyConstant u)
    (spec : ∀ z ∈ D, ∃ x i, s.Active M T d x ∧ i ≤ d ∧ s.l x i = z ∧ u z = s.fwd i)
    (all : ∀ x, s.Active M T d x → ∀ i ≤ d, s.l x i ∈ D ∧ u (s.l x i) = s.fwd i) :
    ∃ N : Match G A B, Change T M N ∧ ∀ x, ¬s.Active N T d x := by
  let f (z : X) := if z ∈ D then u z else M.f z
  have new (x) (hx : s.Active M T d x) (i) (hi : i ≤ d) :
      f (s.l x i) • s.l x i = s.r x i := by
    obtain ⟨a,b⟩ := all _ hx _ hi
    rw [show f (s.l x i) = s.fwd i from (ite_eq_left a).trans b,go]
  have fresh (y) (hy : y ∈ M.src) (h : y ∉ D) (z) (hz : z ∈ D) :
      f y • y ≠ f z • z := by
    obtain ⟨x,i,hx,hi,rfl,_⟩ := spec _ hz
    rw [show f y = M.f y from ite_eq_right h,new _ hx _ hi]
    intro e
    obtain ⟨j,hj,rfl⟩ := before hx hi hy e
    exact h (all _ hx j hj).1
  have inj : InjOn (fun x => f x • x) (M.src ∪ D) := by
    intro x hx y hy eq
    change f x • x = f y • y at eq
    by_cases a : x ∈ D
    · by_cases b : y ∈ D
      · obtain ⟨v,i,hv,hi,rfl,_⟩ := spec _ a
        obtain ⟨w,j,hw,hj,rfl,_⟩ := spec _ b
        rw [new _ hv _ hi,new _ hw _ hj] at eq
        obtain rfl := right_index hc hv hw hi hj eq
        exact congrArg (fun z => s.l z i) (smul_left_cancel _ eq)
      exact (fresh _ (hy.resolve_right b) b _ a eq.symm).elim
    by_cases b : y ∈ D
    · exact (fresh _ (hx.resolve_right a) a _ b eq).elim
    simp only [f,ite_eq_right a,ite_eq_right b] at eq
    exact M.inj (hx.resolve_right a) (hy.resolve_right b) eq
  have sub : M.src ∪ D ⊆ A := by
    rintro z (h|h)
    · exact M.sub h
    obtain ⟨x,i,hx,hi,rfl,_⟩ := spec _ h
    exact (path hx).source i hi
  have into (z) (hz : z ∈ M.src ∪ D) : f z • z ∈ B := by
    by_cases h : z ∈ D
    · obtain ⟨x,i,hx,hi,rfl,_⟩ := spec _ h
      rw [new _ hx _ hi]
      exact ((path hx).fwd i hi).2
    rw [show f z = M.f z from ite_eq_right h]
    exact M.into _ (hz.resolve_right h)
  have loc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(test hd).eventually_eq x,hu.eventually_eq x,M.lc.eventually_eq x]
      with y h a b
    simp only [f,h,a,b]
  let N : Match G A B := ⟨_,M.op.union hd,sub,f,loc,into,inj⟩
  have step : Change T M N := by
    refine ⟨fun _ h => Or.inl h,?_,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      by_cases h : z ∈ D
      · obtain ⟨x,i,hx,hi,rfl,_⟩ := spec _ h
        cases i with
        | zero => exact ((path hx).start.2 hz).elim
        | succ i =>
          rw [((path hx).back i hi).2]
          exact ⟨_,Or.inr (all _ hx i (by omega)).1,new _ hx i (by omega)⟩
      exact ⟨z,Or.inl hz,by change f z • z = _; rw [show f z = M.f z from ite_eq_right h]⟩
    · intro z hz
      by_cases h : z ∈ D
      · obtain ⟨x,i,hx,hi,rfl,_⟩ := spec _ h
        left
        change f _ ∈ T
        rw [show f (s.l x i) = s.fwd i from (ite_eq_left h).trans (all _ hx i hi).2]
        rcases hi.eq_or_lt with rfl|lt
        · exact hx.2.1
        exact (hx.1.2 i lt).1
      exact Or.inr ⟨(show z ∈ M.src ∨ z ∈ D from hz).resolve_right h,ite_eq_right h⟩
    intro z hz
    by_cases h : z ∈ D
    · obtain ⟨x,i,hx,hi,rfl,_⟩ := spec _ h
      right
      change ∀ k z, _ → Edge T z (f _ • _) → _
      rw [new _ hx _ hi]
      exact fun _ _ r e => ⟨i,(path hx).minimalRight hc hi r e,(path hx).reach i hi⟩
    exact Or.inl ⟨(show z ∈ M.src ∨ z ∈ D from hz).resolve_right h,ite_eq_right h⟩
  exact ⟨N,step,fun x h => h.1.1.2 (Or.inr (all _ (old step hc h) 0 (Nat.zero_le _)).1)⟩

end Match.Code
end Paper9.Cut
