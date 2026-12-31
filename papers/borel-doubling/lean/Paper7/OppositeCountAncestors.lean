import Paper7.MeetingBinaryTranslate
import Paper7.MeetingLimit

/-!
# Paper 7, §15.2. The exact list of predecessor types at a meeting

Along a selected block the rooted type of a predecessor determines
its forward path. In particular two different indices at a fixed
depth cannot give equal rooted types, even in a tree with symmetries.
-/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open scoped ENNReal
namespace Paper7.TreeGame
variable {n : ℕ}

theorem InputsBelow.append {x y z : X n} {a b : ℕ} (hx : InputsBelow a x y)
    (hy : InputsBelow b y z) : InputsBelow (a+b) x z := by
  induction a generalizing x with
  | zero =>
    change x = y at hx
    rwa [zero_add,hx]
  | succ a ih =>
    obtain ⟨i,hi,h⟩ := hx
    rw [Nat.succ_add]
    exact ⟨_,hi,ih h⟩

theorem InputsBelow.word {x y : X n} {a : ℕ} (h : InputsBelow a x y) :
    ∃ w : List (Palette n), w.length = a ∧ (w.map generator).prod • x = y := by
  induction a generalizing x with
  | zero =>
    change x = y at h
    exact ⟨[],rfl,by simpa⟩
  | succ a ih =>
    obtain ⟨i,_,e⟩ := h
    obtain ⟨w,l,k⟩ := ih e
    exact ⟨w ++ [i],by simp [l],by simp [mul_smul,k]⟩

namespace Meetings
variable [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t) (P : Propagation p g t d)

def ancestor (k h : ℕ) (z : Ω) (i : Fin (n^h)) := M.vertex k (M.translate k h i z)

theorem below_ancestor (k h : ℕ) (z : Ω) (i : Fin (n^h)) :
    InputsBelow h (M.vertex (k+h) z) (M.ancestor k h z i) :=
  (M.below_iff_translate _ _ _ _).mpr ⟨i,rfl⟩

omit [NeZero n] in
theorem trace (k h : ℕ) (z : Ω) (y : X n) (hy : InputsBelow h (M.vertex (k+h) z) y) :
    (fun u => turn (t u) u)^[h] y = M.vertex (k+h) z := by
  induction h generalizing z with
  | zero => exact hy.symm
  | succ h ih =>
    rw [← Nat.add_assoc] at hy ⊢
    obtain ⟨i,hi,h'⟩ := hy
    obtain ⟨b,e,_⟩ := M.input_type _ _ _ hi
    rw [e] at h'
    rw [iterate_succ_apply',ih _ h']
    exact (M.step _ _).trans (M.same _ _ _)

theorem ancestor_inj (k h : ℕ) (z : Ω) : Injective (M.ancestor k h z) := by
  induction h generalizing z with
  | zero =>
    intro a b _
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    simp only [pow_zero] at *
    omega
  | succ h ih =>
    intro a b e
    let i := digits n h a
    let j := digits n h b
    change M.ancestor k h (M.move (k+h) i.1 z) i.2 =
      M.ancestor k h (M.move (k+h) j.1 z) j.2 at e
    have same : M.vertex (k+h) (M.move (k+h) i.1 z) = M.vertex (k+h) (M.move (k+h) j.1 z) :=
      (M.trace _ _ _ _ (M.below_ancestor k h _ i.2)).symm.trans
        ((congrArg ((fun u => turn (t u) u)^[h]) e).trans
          (M.trace _ _ _ _ (M.below_ancestor k h _ j.2)))
    have fst : i.1 = j.1 := (M.enumerate (k+h) z).injective (Subtype.ext (congrArg t same))
    rw [fst] at e
    exact (digits n h).injective (Prod.ext fst (ih _ e))

theorem move_top (k h : ℕ) (z : Ω) (i : Fin (n^h)) :
    M.vertex (k+h) (M.translate k h i z) = M.vertex (k+h) z := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
    rw [translate,comp_apply,← Nat.add_assoc,← M.step,ih,M.step,M.same]

omit [NeZero n] in
theorem same_later (k l : ℕ) (le : k ≤ l) {z y : Ω} (h : M.vertex k z = M.vertex k y) :
    M.vertex l z = M.vertex l y := by
  induction l,le using Nat.le_induction with
  | base => exact h
  | succ l _ ih => rw [← M.step,← M.step,ih]

omit [NeZero n] in
theorem along (k h : ℕ) (z : Ω) :
    ∃ w : List (Palette n), w.length = h ∧ (w.map generator).prod • M.vertex k z = M.vertex (k+h) z := by
  induction h with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ h ih =>
    obtain ⟨w,l,he⟩ := ih
    exact ⟨t (M.vertex (k+h) z) :: w,by simp [l],by
      rw [List.map_cons,List.prod_cons,mul_smul,he,generator_turn,M.step]; rfl⟩

end Meetings
end Paper7.TreeGame
