import Paper9.CutWalk

/-! §2.3. Reversing a shortest path preserves the distance bounds. A newly inserted backward step loses one unit, so no equally short augmenting walk can use it. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

namespace Match
variable {T : Finset G} {d : ℕ} {M N : Match G A B}

structure Change (T : Finset G) (M N : Match G A B) : Prop where
  left : M.src ⊆ N.src
  right : ∀ y, M.taken y → N.taken y
  label : ∀ x ∈ N.src, N.f x ∈ T ∨ (x ∈ M.src ∧ N.f x = M.f x)
  step : ∀ x ∈ N.src, (x ∈ M.src ∧ N.f x = M.f x) ∨
    ∀ k z, M.Reach T k z → Edge T z (N.f x • x) → ∃ i ≤ k, M.Reach T i x

namespace Change
variable (u : Change T M N)
include u

lemma next {k z x} (r : M.Reach T k z) (hx : x ∈ N.src) (e : Edge T z (N.f x • x)) :
    ∃ i ≤ k+1, M.Reach T i x := by
  rcases u.step x hx with ⟨h,eq⟩ | short
  · rw [eq] at e
    exact ⟨_,le_rfl,.step r h e⟩
  obtain ⟨i,le,h⟩ := short k z r e
  exact ⟨i,le.trans (Nat.le_succ _),h⟩

lemma transfer {i x} (h : N.Reach T i x) : ∃ j ≤ i, M.Reach T j x := by
  induction h with
  | start a b => exact ⟨_,le_rfl,.start a fun t => b (u.left t)⟩
  | step _ hm e ih =>
    obtain ⟨k,l,r⟩ := ih
    obtain ⟨j,hj,h⟩ := u.next r hm e
    exact ⟨j,hj.trans (Nat.succ_le_succ l),h⟩

lemma clean (hc : M.Clean T d) : N.Clean T d := by
  intro i x y l r e hb
  obtain ⟨j,hj,h⟩ := u.transfer r
  exact u.right y (hc (hj.trans_lt l) h e hb)

lemma length (hc : M.Clean T d) {a b} (p : N.Path T d a b) {i k} (hi : i ≤ d)
    (r : M.Reach T k (a i)) : i ≤ k := by
  by_contra! lt
  have later (s : ℕ) (lo : i ≤ s) (hs : s ≤ d) :
      ∃ j < s, M.Reach T j (a s) := by
    induction s, lo using Nat.le_induction with
    | base => exact ⟨_,lt,r⟩
    | succ s _ ih =>
      obtain ⟨j,l,h⟩ := ih (by omega)
      obtain ⟨t,e,w⟩ := u.next h (p.back s hs).1 ((p.back s hs).2.symm ▸ (p.fwd s (by omega)).1)
      exact ⟨_,by omega,w⟩
  obtain ⟨j,l,h⟩ := later d hi le_rfl
  exact p.stop (u.right _ (hc l h (p.fwd d le_rfl).1 (p.fwd d le_rfl).2))

lemma same (hc : M.Clean T d) {a b} (p : N.Path T d a b) (i) (hi : i < d) :
    a (i+1) ∈ M.src ∧ N.f (a (i+1)) = M.f (a (i+1)) := by
  refine (u.step _ (p.back i hi).1).resolve_right ?_
  intro short
  obtain ⟨k,le,h⟩ := u.transfer (p.reach i hi.le)
  obtain ⟨t,l,w⟩ := short k _ h ((p.back i hi).2.symm ▸ (p.fwd i hi.le).1)
  exact Nat.not_succ_le_self i ((u.length hc p hi w).trans (l.trans le))

end Change
end Match
end Paper9.Cut
