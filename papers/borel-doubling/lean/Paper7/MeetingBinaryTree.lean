import Paper7.TreeSpace
import Paper7.ScoreTree

/-!
# Paper 7, §15.5. Lifting two physical inputs

Two different incoming colors can lead to equal rooted types. A physical
vertex therefore retains the group element used to reach it from the
root. Incoming steps are distinct there, and reversing a fixed color at
the same endpoint recovers a unique starting vertex.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ step_injective step_mul_self)
namespace Paper7.TreeGame

/-- Incoming paths of the indicated length, with no stationary steps. -/
def InputsBelow {n : ℕ} : ℕ → X n → X n → Prop
  | 0, x, y => x = y
  | r+1, x, y => ∃ i ∈ (star x).inc, InputsBelow r (turn i x) y

abbrev BinaryBelow := InputsBelow (n := 2)

namespace Binary

def colors (x : X 2) : Fin 2 ≃ ↥(star x).inc :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,Star.sizeIn])

def pred (x : X 2) (a : Γ 2) (b : Fin 2) :=
  generator (colors (a • x) b).val * a

theorem pred_type (x : X 2) (a : Γ 2) (b : Fin 2) :
    pred x a b • x = turn (colors (a • x) b).val (a • x) := by
  rw [pred,mul_smul,generator_turn]

theorem gen_injective : Injective (generator (n := 2)) :=
  fun _ _ h => Fin.succ_injective _ (step_injective 2 h)

theorem cancel (c : Palette 2) (a : Γ 2) : generator c * (generator c * a) = a := by
  rw [← mul_assoc,show generator c * generator c = 1 from step_mul_self _ _,one_mul]

theorem colors_ne (x : X 2) : (colors x 0).val ≠ (colors x 1).val :=
  fun e => zero_ne_one ((colors x).injective (Subtype.ext e))

variable (t : X 2 → Palette 2)

def forward (x : X 2) (a : Γ 2) := generator (t (a • x)) * a

theorem chosen (x : X 2) (a : Γ 2) (b : Fin 2) :
    forward t x (pred x a b) = a ↔
      t (turn (colors (a • x) b).val (a • x)) = (colors (a • x) b).val := by
  rw [forward,pred_type]
  constructor
  · intro h
    exact gen_injective (mul_right_cancel (h.trans (cancel (colors (a • x) b).val a).symm))
  · intro h
    rw [h]
    exact cancel _ _

variable (load : X 2 → Scores.Load) (mark : X 2 → Bool)

def Rule : Prop :=
  ∀ x i j, i ∈ (star x).inc → j ∈ (star x).inc → i ≠ j →
    t (turn i x) = i → t (turn j x) = j →
    0 < (load (turn i x)).flow → 0 < (load (turn j x)).flow →
    Scores.Meeting (load (turn i x)) (load (turn j x)) (load x) (mark x)

variable {t load mark} (meet : Rule t load mark)

def tree (x : X 2) (meet : Rule t load mark) : Scores.Tree (Γ 2) (X 2) where
  L a := pred x a 0
  R a := pred x a 1
  distinct a := fun e => colors_ne (a • x) (gen_injective (mul_right_cancel e))
  select := forward t x
  kind a := a • x
  step y := turn (t y) y
  follows a := by rw [forward,mul_smul,generator_turn]
  recover := by
    intro a b h e
    unfold forward at e
    rw [h] at e
    exact mul_left_cancel e
  load a := load (a • x)
  mark a := mark (a • x)
  meeting := by
    intro a hl hr
    rw [pred_type,pred_type]
    exact meet _ _ _ (Subtype.property _) (Subtype.property _) (colors_ne _)
      ((chosen t x a 0).mp hl) ((chosen t x a 1).mp hr)

theorem below_iff (x : X 2) (r : ℕ) (a : Γ 2) (y : X 2) :
    BinaryBelow r (a • x) y ↔ ∃ b : Γ 2, (tree x meet).Below r a b ∧ b • x = y := by
  induction r generalizing a with
  | zero => simp [BinaryBelow,InputsBelow,Scores.Tree.Below]
  | succ r ih =>
    rw [BinaryBelow,InputsBelow]
    constructor
    · rintro ⟨i,hi,hy⟩
      obtain ⟨j,hj⟩ := (colors (a • x)).surjective ⟨i,hi⟩
      have h : BinaryBelow r (pred x a j • x) y := by rw [pred_type,hj]; exact hy
      obtain ⟨b,hb,e⟩ := (ih _).mp h
      refine ⟨b,?_,e⟩
      rcases show j = 0 ∨ j = 1 from by omega with rfl|rfl
      · exact .inl hb
      · exact .inr hb
    · rintro ⟨b,hb,e⟩
      have h (j) (d : (tree x meet).Below r (pred x a j) b) :
          BinaryBelow r (turn (colors (a • x) j).val (a • x)) y := by
        rw [← pred_type]
        exact (ih _).mpr ⟨b,d,e⟩
      rcases hb with d|d
      · exact ⟨_,(colors (a • x) 0).property,h 0 d⟩
      · exact ⟨_,(colors (a • x) 1).property,h 1 d⟩

theorem marked_iff (x : X 2) (r : ℕ) (a : Γ 2) (y : X 2) :
    y ∈ (tree x meet).markedKinds r a ↔ BinaryBelow r (a • x) y ∧ mark y = true := by
  rw [Scores.Tree.mem_markedKinds,below_iff meet]
  constructor
  · rintro ⟨b,hb,hm,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,hm⟩
  · rintro ⟨⟨b,hb,rfl⟩,hm⟩
    exact ⟨b,hb,hm,rfl⟩

end Binary
end Paper7.TreeGame
