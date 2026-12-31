import Paper5.ReductionMetric
import Paper5.ReductionInitial

/-! # Short routes through the complement of the holes, equation (35)

Distances are stated as existence of walks of at most a given length.
During a run through a hole we remember just the vertices visited
since the last exterior vertex. Their number bounds the length needed
to reach any of them, even if the original walk has repetitions.
-/

namespace Paper5.Reduction
open Classical Finset Cayley

variable {G : Type} [Group G] {S : Finset G} {P : Set G} {m n p : ℕ}
  {C : ℤ} {f : G → G → ℤ}

def Reach {X : Type} (r : X → X → Prop) : ℕ → X → X → Prop
  | 0,x,y => x = y
  | n+1,x,y => Reach r n x y ∨ ∃ z, Reach r n x z ∧ r z y

namespace Reach
variable {X : Type} {r : X → X → Prop} {x y z : X}

theorem refl (n : ℕ) (x : X) : Reach r n x x := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact .inl ih

theorem mono (h : Reach r m x y) (le : m ≤ n) : Reach r n x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem next (h : Reach r m x y) (t : r y z) : Reach r (m+1) x z := .inr ⟨y,h,t⟩

theorem add (h : Reach r m x y) (t : Reach r n y z) : Reach r (m+n) x z := by
  induction n generalizing z with
  | zero => exact (show y = z from t) ▸ h
  | succ n ih =>
    rcases t with t|⟨w,t,u⟩
    · exact .inl (ih t)
    · exact (ih t).next u

theorem map {q : X → X → Prop} (h : Reach r n x y) (inc : ∀ u v, r u v → q u v) :
    Reach q n x y := by
  induction n generalizing y with
  | zero => exact h
  | succ n ih =>
    rcases h with h|⟨z,h,t⟩
    · exact .inl (ih h)
    · exact (ih h).next (inc _ _ t)

theorem rev (h : Reach r n x y) (sym : ∀ u v, r u v → r v u) : Reach r n y x := by
  induction n generalizing y with
  | zero => exact (show x = y from h).symm
  | succ n ih =>
    rcases h with h|⟨z,h,t⟩
    · exact .inl (ih h)
    · rw [add_comm]
      exact ((refl 0 y).next (sym _ _ t)).add (ih h)

end Reach

def Edge (S : Finset G) (x y : G) := ∃ s ∈ S, x*s = y

structure Holes (S : Finset G) (P : Set G) (m : ℕ) where
  part : G → Finset G
  mem : ∀ x ∈ P, x ∈ part x
  size : ∀ x ∈ P, (part x).card ≤ m
  same : ∀ x ∈ P, ∀ y ∈ P, Edge S x y → part x = part y

def Short (S : Finset G) (C : ℤ) (P : Set G) (f : G → G → ℤ) (m p : ℕ) :=
  ∀ x ∉ P, ∀ y ∉ P, Reach (Edge S) (m+1) x y → Reach (FreeStep S C P f) p x y

theorem Short.extend (a : Holes S P m) (s : Short S C P f m p)
    {x y : G} (hx : x ∉ P) (hy : y ∉ P) (h : Reach (Edge S) n x y) :
    Reach (FreeStep S C P f) (p*n) x y := by
  let R := FreeStep S C P f
  have track (j : ℕ) (z : G) (hz : Reach (Edge S) j x z) :
      (z ∉ P ∧ Reach R (p*j) x z) ∨
      (z ∈ P ∧ ∃ w ∉ P, Reach R (p*j) x w ∧
        ∃ U : Finset G, z ∈ U ∧ U ⊆ a.part z ∧ ∀ v ∈ U, Reach (Edge S) U.card w v) := by
    induction j generalizing z with
    | zero =>
      have eq : x = z := hz
      exact .inl ⟨eq ▸ hx,eq ▸ Reach.refl _ x⟩
    | succ j ih =>
      have le : p*j ≤ p*(j+1) := by rw [Nat.mul_succ]; omega
      rcases hz with hz|⟨u,hu,t⟩
      · rcases ih z hz with ⟨o,r⟩|⟨i,w,o,r,b⟩
        · exact .inl ⟨o,r.mono le⟩
        · exact .inr ⟨i,w,o,r.mono le,b⟩
      rcases ih u hu with ⟨o,r⟩|⟨i,w,o,r,U,mem,sub,d⟩
      · have direct := (Reach.refl 0 u).next t
        by_cases e : z ∈ P
        · refine .inr ⟨e,u,o,r.mono le,{z},mem_singleton_self _,singleton_subset_iff.mpr
            (a.mem z e),fun v hv => ?_⟩
          rw [mem_singleton.mp hv,card_singleton]
          exact direct
        · rw [Nat.mul_succ]
          exact .inl ⟨e,r.add (s u o z e (direct.mono (by omega)))⟩
      · by_cases e : z ∈ P
        · rw [a.same u i z e t] at sub
          refine .inr ⟨e,w,o,r.mono le,?_⟩
          by_cases old : z ∈ U
          · exact ⟨U,old,sub,d⟩
          refine ⟨insert z U,mem_insert_self _ _,insert_subset (a.mem z e) sub,fun v hv => ?_⟩
          rw [card_insert_of_notMem old]
          rcases mem_insert.mp hv with rfl|hv
          · exact (d u mem).next t
          · exact .inl (d _ hv)
        · rw [Nat.mul_succ]
          have len := (card_le_card sub).trans (a.size u i)
          exact .inl ⟨e,r.add (s w o z e (((d u mem).next t).mono (by omega)))⟩
  exact ((track n y h).resolve_right (fun t => hy t.1)).2

end Paper5.Reduction
