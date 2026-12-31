import Paper7.MeetingPath
import Paper7.MeetingBinaryTree

/-!
# Paper 7, §§14.4–15.5. Translating full predecessor levels

At each height the first digit chooses an input to the top meeting.
The remaining digits descend recursively from that translated label.
This yields exactly the predecessor types, with repetitions allowed.
-/

noncomputable section
open Function Set Classical MeasureTheory Paper7.Layer Paper7.Threshold
namespace Paper7.TreeGame.Meetings

variable {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} (M : Meetings μ p g t)

def digits (n : ℕ) [NeZero n] (h : ℕ) : Fin (n^(h+1)) ≃ Cyclic n × Fin (n^h) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_congr (@Multiplicative.toAdd (ZMod n)),ZMod.card,pow_succ'])

def translate (k : ℕ) : (h : ℕ) → Fin (n^h) → Ω → Ω
  | 0, _ => id
  | h+1, i => translate k h (digits n h i).2 ∘ M.move (k+h) (digits n h i).1

theorem translate_preserves (k h : ℕ) (i : Fin (n^h)) :
    MeasurePreserving (M.translate k h i) μ μ := by
  induction h with
  | zero => exact MeasurePreserving.id _
  | succ h ih => exact (ih _).comp (M.preserves (k+h) _)

omit [NeZero n] in
theorem input_type (k : ℕ) (z : Ω) (i : Palette n) (hi : i ∈ (star (M.vertex (k+1) z)).inc) :
    ∃ b, turn i (M.vertex (k+1) z) = M.vertex k (M.move k b z) ∧
      t (turn i (M.vertex (k+1) z)) = i := by
  obtain ⟨b,rfl⟩ := (M.inputs k z i).mp hi
  exact ⟨b,M.preceding k z b,by rw [M.preceding]⟩

theorem below_iff_translate (k h : ℕ) (z : Ω) (y : X n) :
    InputsBelow h (M.vertex (k+h) z) y ↔
      ∃ i, M.vertex k (M.translate k h i z) = y := by
  induction h generalizing z with
  | zero =>
    constructor
    · exact fun h => ⟨⟨0,by simp⟩,h⟩
    · exact fun ⟨_,h⟩ => h
  | succ h ih =>
    rw [InputsBelow,← Nat.add_assoc]
    constructor
    · rintro ⟨c,hc,hy⟩
      obtain ⟨b,hb,_⟩ := M.input_type (k+h) z c hc
      rw [hb] at hy
      obtain ⟨a,ha⟩ := (ih _).mp hy
      exact ⟨(digits n h).symm (b,a), by rw [translate,Equiv.apply_symm_apply]; exact ha⟩
    · rintro ⟨i,e⟩
      let b := (digits n h i).1
      refine ⟨t (M.vertex (k+h) (M.move (k+h) b z)),
        (M.inputs (k+h) z _).mpr ⟨b,rfl⟩,?_⟩
      rw [M.preceding]
      exact (ih _).mpr ⟨(digits n h i).2,e⟩

end Paper7.TreeGame.Meetings
