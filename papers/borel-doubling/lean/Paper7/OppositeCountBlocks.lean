import Paper7.OppositeCountAncestors
import Paper7.Opposite

/-! # Paper 7, §15.2. One mark per full block and counting by depth -/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open scoped ENNReal Paper7.TreeGame.Fine
namespace Paper7.TreeGame
variable {n : ℕ}

namespace Meetings
variable [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t) (P : Propagation p g t d)

def Full (p : EdgeField n) (t : X n → Palette n) (R : ℕ) (x : X n) : Prop :=
  ∀ y, InputsBelow R x y → 0 < p (t y) (turn (t y) y)

variable {R : ℕ} {f : X n → X n} (s : Fine.Choice n R f)

omit [NeZero n] in
theorem block_mark (hn : 2 ≤ n) (hi : Injective f) (t : X n → Palette n)
    (best : ∀ x i, i ∈ (star x).out → s.crossingScore i (turn i x) ≤
      s.crossingScore (t x) (turn (t x) x))
    {x : X n} (full : Full (s.routes.net s.routes.R) t R x)
    (chosen : ∀ a < R, ∀ y, InputsBelow a x y → ∀ i ∈ (star y).inc, t (turn i y) = i) :
    ∃ l : Fin R, ∃ y, InputsBelow l.val x y ∧ s.Marked y := by
  have promote (h : ℕ) (z : X n) (good : Full (s.routes.net s.routes.R) t h z)
      (no : ∀ l < h, ∀ y, InputsBelow l z y → ¬ s.Marked y)
      (ch : ∀ a < h, ∀ y, InputsBelow a z y → ∀ i ∈ (star y).inc, t (turn i y) = i) :
      h+1 ≤ s.crossingScore (t z) (turn (t z) z) := by
    induction h generalizing z with
    | zero => exact (s.crossingScore_pos _ _).mpr (good _ rfl)
    | succ h ih =>
      have a (i) (hi' : i ∈ (star z).inc) : h+1 ≤ s.crossingScore i z := by
        have e := ih (turn i z) (fun y hy => good y ⟨_,hi',hy⟩)
          (fun l hl y hy => no (l+1) (by omega) y ⟨_,hi',hy⟩)
          (fun l hl y hy => ch (l+1) (by omega) y ⟨_,hi',hy⟩)
        rw [ch 0 (by omega) z rfl i hi',invol] at e
        exact e
      obtain ⟨i,ho,e⟩ := s.promote hn hi z (no 0 (by omega) z rfl) (h+1) (by omega) a
      exact e.trans (best z _ ho)

  by_contra no
  have h := promote R x full
    (fun l hl y hy hm => no ⟨⟨l,hl⟩,y,hy,hm⟩) chosen
  exact Nat.not_succ_le_self R (h.trans (s.crossingScore_le _ _))

theorem all_chosen (k h : ℕ) (z : Ω) :
    ∀ a < h, ∀ y, InputsBelow a (M.vertex (k+h) z) y →
      ∀ i ∈ (star y).inc, t (turn i y) = i := by
  intro a ha y hy i hi
  let b := k+h-a-1
  rw [show k+h = (b+1)+a by unfold b; omega] at hy
  obtain ⟨j,rfl⟩ := (M.below_iff_translate _ _ _ _).mp hy
  exact (M.input_type _ _ _ hi).choose_spec.2

omit [NeZero n] in
private theorem pigeon {I : Type} [Fintype I] (hr : 0 < R) (l : I → Fin R) :
    ∃ j, Fintype.card I ≤ R * (Finset.univ.filter (fun i => l i = j)).card := by
  let c (j) := (Finset.univ.filter (fun i => l i = j)).card
  obtain ⟨j,_,max⟩ := Finset.exists_max_image Finset.univ c ⟨⟨0,hr⟩,Finset.mem_univ _⟩
  have e : ∑ i, c i = Fintype.card I := by
    unfold c
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have h := Finset.sum_le_sum max
  rw [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact ⟨j,h⟩

theorem count_blocks (hn : 2 ≤ n) (hr : 0 < R) (hi : Injective f)
    (M : Meetings μ (s.routes.net s.routes.R) g t)
    (best : ∀ x i, i ∈ (star x).out → s.crossingScore i (turn i x) ≤
      s.crossingScore (t x) (turn (t x) x))
    (k h : ℕ) (z : Ω) (U : Finset (Fin (n^h)))
    (good : ∀ i ∈ U, Full (s.routes.net s.routes.R) t R (M.ancestor (k+R) h z i)) :
    ∃ a : ℕ, h ≤ a ∧ a < R+h ∧ ∃ A : Finset (X n), U.card ≤ R*A.card ∧
      ∀ y ∈ A, InputsBelow a (M.vertex (k+R+h) z) y ∧ s.Marked y := by
  let v := M.ancestor (k+R) h z
  choose l y below marked using fun i : U => block_mark s hn hi t best (good _ i.property)
    (M.all_chosen k R (M.translate (k+R) h i.val z))
  obtain ⟨j,bound⟩ := pigeon hr l
  let S := Finset.univ.filter fun i => l i = j
  have spec (i : U) (h : i ∈ S) : InputsBelow j.val (v i) (y i) := by
    rw [← (Finset.mem_filter.mp h).2]
    exact below i
  have tr (i : U) (hs : i ∈ S) : (fun u => turn (t u) u)^[j.val] (y i) = v i := by
    have b := spec i hs
    unfold v ancestor at b ⊢
    generalize M.translate _ _ _ _ = u at b ⊢
    rw [show k+R = k+(R-j.val)+j.val by omega] at b ⊢
    exact M.trace _ _ _ _ b
  have inj : Set.InjOn y (S : Set U) := by
    intro i hi' a ha e
    have eq := ((tr i hi').symm.trans (congrArg ((fun u => turn (t u) u)^[j.val]) e)).trans
      (tr a ha)
    exact Subtype.ext (M.ancestor_inj _ _ _ eq)
  refine ⟨h+j.val,by omega,by omega,S.image y,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj]
    rwa [Fintype.card_coe] at bound
  · intro u hu
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(M.below_ancestor (k+R) h z i).append (spec i hi'),marked i⟩

end Meetings
end Paper7.TreeGame
