import Paper7.GardenPlan
import Paper7.BranchColor

/-! # Paper 7, §13.2. From the empty word to each inserted branch -/

noncomputable section
open Paper7.Growth Paper7.Threshold Paper7.Barrier
open Function Set Classical
namespace Paper7.TreeGame.Garden

variable {n K : ℕ} {p : EdgeField n} {R : List Bool → Palette n → X n → Prop}

theorem to_branch (T : Orchard n p R) (j : ℕ) :
    ∃ x : T.Y, T.word x = List.replicate j false ∧ heightLabel (T.word x) = 0 ∧
      ∃ w : List (Palette n), w.length = j ∧ w.foldr turn (T.pt T.root) = T.pt x := by
  induction j with
  | zero => exact ⟨T.root,T.empty,by rw [T.empty];rfl,[],rfl,rfl⟩
  | succ j ih =>
    obtain ⟨y,hy,h0,w,hw,he⟩ := ih
    exact ⟨T.next y false,by rw [T.append,hy,List.replicate_succ],
      by rw [T.append,heightLabel,h0],T.child y false :: w,
      by rw [List.length_cons,hw],by rw [List.foldr_cons,he,T.step]⟩

namespace Plan

variable (L : Plan n K) (P : Coloring n) (a : X n → ℕ)
    (T : Orchard n p (L.request P a))

theorem branch (j : ℕ) (hj : Odd j) :
    ∃ z : X n, (∃ w : List (Palette n), w.length = j+1 ∧ w.foldr turn (T.pt T.root) = z) ∧
      ∀ u ∈ L.sites j, P.Legal z 0 0 u ∧ a (P.walk z 0 u) ≤ K+1 := by
  obtain ⟨x,hx,h0,w,hw,he⟩ := to_branch T j
  have hm : marked (T.word x) := by simp [marked,hx,hj]
  have h := T.port x h0
  rw [request,ite_eq_left ⟨hm,rfl⟩,hx,List.length_replicate] at h
  exact ⟨turn 0 (T.pt x),⟨0::w,by simp [hw],by rw [List.foldr_cons,he]⟩,h⟩

theorem at_radius (j : ℕ) (hj : Odd j) (r : ℕ) (hr : r ∈ L.block j)
    (fit : L.d j r ≤ depth K j r) :
    ∃ z : X n,
      (∀ v : Fin (depth K j r - L.d j r) → Fin (2*n),
        let u := expand (L.d j r) (L.words j r) v
        P.Legal z 0 0 u ∧ a (P.walk z 0 u) ≤ K+1 ∧
        ∃ t : List (Palette n), t.length ≤ r-(K+1) ∧ t.foldr turn (T.pt T.root) = P.walk z 0 u) := by
  obtain ⟨z,⟨w,hw,he⟩,h⟩ := L.branch P a T j hj
  refine ⟨z,fun v => ?_⟩
  let u := expand (L.d j r) (L.words j r) v
  obtain ⟨legal,near⟩ := h u ⟨r,hr,fit,v,rfl⟩
  obtain ⟨m,hm,em⟩ := P.terminal_word z 0 u
  refine ⟨legal,near,m ++ w,?_,by rw [List.foldr_append,he,em]⟩
  have val := (L.lower j).trans (Finset.mem_Ico.mp hr).1
  rw [List.length_append,hw,hm,expand_size,Nat.add_sub_of_le fit]
  unfold depth
  omega

end Plan
end Paper7.TreeGame.Garden
