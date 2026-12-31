import Paper7.MarkGame

/-! # Paper 7, §14.4. Playing the factor games together

A board is indexed by a group element. Each move owned by player I
reads either a bit of the given factor name or a strictly earlier reply
on another board. This is the simultaneous construction of Mar17,
Lemma 2.7. All updates at a fixed round are continuous.
-/

noncomputable section
open Paper2.EdgeGame Function Set Classical
namespace Paper7.MarksGame

variable {D I H : Type} [Group H] {S : Schedule D I} {i : I}

structure Board (S : Schedule D I) (i : I) (H : Type) [Group H] where
  route : D → H × (ℕ ⊕ D)
  outside : ∀ d, S.owner d ≠ i → route d = (1,Sum.inr d)
  earlier : ∀ d, S.owner d = i → ∀ h e, route d = (h,Sum.inr e) → S.time e < S.time d
  key : ℕ → D
  head : ∀ j, route (key j) = (1,Sum.inl j)

abbrev Name (H : Type) := H → ℕ → Bool

def move (g : H) (x : Name H) : Name H := fun h => x (g⁻¹*h)

namespace Board
variable (B : Board S i H) (τ : Second ℕ)

private def update (k : ℕ) (prev : Fin k → Name H → H → ℕ) (x : Name H) (g : H) : ℕ :=
  if h : ∃ d, S.time d = k ∧ S.owner d = i then
    let r := B.route h.choose
    match r.2 with
    | .inl j => if x (g*r.1) j then 1 else 0
    | .inr e => if lt : S.time e < k then
        τ (S.time e) (fun j => prev ⟨j.val,by omega⟩ x (g*r.1)) else 0
  else 0

private def input (k : ℕ) : Name H → H → ℕ :=
  B.update τ k (fun j => input j.val)
termination_by k
decreasing_by exact j.isLt

private theorem rec_input (k : ℕ) (x : Name H) (g : H) :
    B.input τ k x g = B.update τ k (fun j => B.input τ j.val) x g := by
  rw [input]

private theorem input_move (k : ℕ) (x : Name H) (g h : H) :
    B.input τ k (move h x) g = B.input τ k x (h⁻¹*g) := by
  induction k using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    rw [rec_input,rec_input]
    unfold update
    split
    · dsimp only
      split
      · simp only [move,mul_assoc]
        rfl
      · split
        · congr 1
          funext j
          rw [ih _ (by omega),mul_assoc]
        · rfl
    · rfl

private theorem input_cont (k : ℕ) (g : H) : Continuous (fun x => B.input τ k x g) := by
  induction k using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    rw [show (fun x => B.input τ k x g) =
      (fun x => B.update τ k (fun j => B.input τ j.val) x g) from funext fun x => B.rec_input τ k x g]
    unfold update
    split
    · dsimp only
      split
      · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:ℕ) else 0)).comp
          ((continuous_apply _).comp (continuous_apply _))
      · split
        · exact (continuous_of_discreteTopology (f := τ _)).comp
            (continuous_pi fun j => ih _ (by omega) _)
        · exact continuous_const
    · exact continuous_const

def play (x : Name H) (g : H) := S.read i (fun k => B.input τ k x g)
  (againstFirst τ fun k => B.input τ k x g)

theorem continuous_play (g : H) : Continuous (fun x => B.play τ x g) := by
  apply continuous_pi
  intro d
  have m := continuous_of_discreteTopology (f := fun t : ℕ => decide (t ≠ 0))
  unfold play Schedule.read
  split
  · exact m.comp (B.input_cont τ _ _)
  · exact m.comp ((continuous_of_discreteTopology (f := τ _)).comp
      (continuous_pi fun _ => B.input_cont τ _ _))

def value (x : Name H) (g : H) : ℕ ⊕ D → Bool
  | .inl j => x g j
  | .inr d => decide (τ (S.time d) (fun j => B.input τ j.val x g) ≠ 0)

theorem play_eq (x : Name H) (g : H) (d : D) :
    B.play τ x g d = B.value τ x (g * (B.route d).1) (B.route d).2 := by
  unfold play Schedule.read
  by_cases m : S.owner d = i
  · rw [ite_eq_left m,rec_input]
    have h : ∃ v, S.time v = S.time d ∧ S.owner v = i := ⟨d,rfl,m⟩
    unfold update
    rw [dite_eq_left h,S.unique h.choose_spec.1]
    generalize eq : B.route d = v
    obtain ⟨b,j⟩ := v
    cases j with
    | inl j => simp [value]
    | inr e =>
      simp only
      split
      · rfl
      · rename_i he
        exact (he (B.earlier d m b e (by assumption))).elim
  · rw [ite_eq_right m,B.outside d m]
    simp only [mul_one]
    rfl

theorem play_move (x : Name H) (g h : H) :
    B.play τ (move h x) g = B.play τ x (h⁻¹*g) := by
  unfold play
  rw [show (fun k => B.input τ k (move h x) g) = (fun k => B.input τ k x (h⁻¹*g))
    from funext fun k => B.input_move τ k x g h]

theorem key_bit (x : Name H) (g : H) (k : ℕ) : B.play τ x g (B.key k) = x g k := by
  rw [play_eq,B.head]
  simp [value]

theorem translate (x : Name H) (h : H) {d e : D}
    (route : B.route e = (h*(B.route d).1,(B.route d).2)) :
    B.play τ x h d = B.play τ x 1 e := by
  rw [play_eq,play_eq,route]
  simp

end Board
end Paper7.MarksGame
