import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Paper5.BoundaryCoding
import Paper5.Coind

/-!
# Paper 5, §9.3. Extending a finite word to an end

On the open discrete set of finite words we send the identity to a
constant ray and extend equivariantly. On the closed complement the map
is the identity. The two definitions together give a Borel map.
-/

noncomputable section

namespace Paper5.Boundary

open Paper4

variable {κ : Type*}

theorem finite_word {w : Word κ} (hw : ¬ w.IsInfinite) :
    ∃ g : FreeGroup κ, g • Word.empty = w := by
  unfold Word.IsInfinite at hw
  push Not at hw
  obtain ⟨n, hn⟩ := hw
  induction n generalizing w with
  | zero =>
    refine ⟨1, ?_⟩
    rw [one_smul]
    apply Word.ext
    intro i
    induction i with
    | zero => exact hn.symm
    | succ i ih => exact (w.ended (n := i) ih.symm).symm
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (w := w.tail) hn
    cases h : w 0 with
    | none =>
      refine ⟨1, ?_⟩
      rw [one_smul]
      apply Word.ext
      intro i
      induction i with
      | zero => exact h.symm
      | succ i ih => exact (w.ended (n := i) ih.symm).symm
    | some l =>
      refine ⟨FreeGroup.mk [l] * g, ?_⟩
      rw [mul_smul, hg, Word.smul_letter, Word.push_of_ne (show w.tail 0 ≠ some (bar l) from w.reduced h)]
      apply Word.ext
      rintro (_ | i)
      · exact h.symm
      · rfl

theorem empty_injective : Function.Injective (fun g : FreeGroup κ => g • (Word.empty : Word κ)) := by
  classical
  intro g h he
  have hw : g.toWord = h.toWord := by
    apply List.ext_getElem?
    intro i
    rw [← Word.smul_empty_apply, ← Word.smul_empty_apply]
    exact congrArg (fun w : Word κ => w i) he
  exact FreeGroup.mk_toWord.symm.trans ((congrArg FreeGroup.mk hw).trans FreeGroup.mk_toWord)

open Classical in
def extend (i : κ) (w : Word κ) : ends κ :=
  if h : w.IsInfinite then ⟨w, h⟩ else (finite_word h).choose • ray i

theorem extend_end (i : κ) (x : ends κ) : extend i x = x :=
  dite_eq_left x.property

theorem extend_finite (i : κ) (g : FreeGroup κ) :
    extend i (g • Word.empty) = g • ray i := by
  have hn : ¬ (g • (Word.empty : Word κ)).IsInfinite := by
    intro h
    have h' := h.smul g⁻¹
    rw [inv_smul_smul] at h'
    exact h' 0 rfl
  rw [extend, dite_eq_right hn, empty_injective (finite_word hn).choose_spec]

theorem extend_smul (i : κ) (g : FreeGroup κ) (w : Word κ) :
    extend i (g • w) = g • extend i w := by
  by_cases h : w.IsInfinite
  · rw [extend, dite_eq_left (h.smul g), extend, dite_eq_left h]
    rfl
  obtain ⟨a, rfl⟩ := finite_word h
  rw [← mul_smul, extend_finite, extend_finite, mul_smul]

theorem measurable_extend [MeasurableSpace (Word κ)] [BorelSpace (Word κ)]
    [MeasurableSpace (ends κ)] [BorelSpace (ends κ)] (i : κ) :
    Measurable (extend i) := by
  apply measurable_of_isOpen
  intro U hU
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hU
  let W := extend i ⁻¹' (Subtype.val ⁻¹' V)
  have h : IsOpen (W \ (ends κ : Set (Word κ))) := by
    rw [isOpen_iff_forall_mem_open]
    rintro w ⟨hw, hn⟩
    change ¬ w.IsInfinite at hn
    unfold Word.IsInfinite at hn
    push Not at hn
    obtain ⟨n, he⟩ := hn
    exact ⟨{w}, Set.singleton_subset_iff.mpr ⟨hw, fun hi => hi n he⟩,
      isOpen_singleton he, Set.mem_singleton _⟩
  have e : W = (W \ (ends κ : Set (Word κ))) ∪ ((ends κ : Set (Word κ)) ∩ V) := by
    ext w
    by_cases hw : w ∈ ends κ
    · have he := extend_end i ⟨w, hw⟩
      change extend i w = _ at he
      simp [W, hw, he]
    · simp [hw]
  change MeasurableSet W
  rw [e]
  exact h.measurableSet.union (closed_ends.measurableSet.inter hv.measurableSet)

end Paper5.Boundary
