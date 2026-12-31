import ExceptionalSets.Layer

/-! §4.1. The deterministic visit bound, before averaging. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

def visits (w : Path T) (x : ℤ_[p]) (P : Set ℤ_[p]) :=
  (Finset.range (w.len+1) |>.filter fun i => w.atTime i x ∈ P).card

/-- A choice of paths, fixed on precision-s balls. The time assignment
to the list of isometries is valid on the entire starting ball. -/
structure Script (T : Pair p) (s k : ℕ) (f : ℤ_[p] → ℤ_[p]) where
  metric : Isometry f
  word : ℤ_[p] → Path T
  same : ∀ x y, y ∈ ball s x → word x = word y
  finish : ∀ x, (word x).atTime (word x).len x = f x
  slots : ∃ v : ℕ → ℤ_[p] → ℤ_[p], (∀ j, Isometry (v j)) ∧
    ∀ x, ∃ a : ℕ → ℕ, InjOn a (Iic (word x).len) ∧
      ∀ y ∈ ball s x, ∀ i ≤ (word x).len, a i < k ∧ (word x).atTime i y = v (a i) y

theorem Move.choose_script (h : Move T P s D f k) :
    ∃ R : Script T s k f, ∀ x, P.accepts ((R.word x).edges x) := by
  obtain ⟨m,v,met,run⟩ := h
  choose w a inj ok act using run
  let z (x : ℤ_[p]) : ℤ_[p] := (PadicInt.toZModPow s x).val
  have pre (x) : x ∈ ball s (z x) := by simp [z,ball]
  refine ⟨⟨m,w ∘ z,?_,fun x => (act _ x (pre x)).1,⟨v,met,?_⟩⟩,fun x => ok _ x (pre x)⟩
  · intro x y eq
    simp only [Function.comp_apply,z,show PadicInt.toZModPow s y = PadicInt.toZModPow s x from eq]
  · intro x
    refine ⟨a (z x),inj _,fun y hy i hi => ?_⟩
    rw [same_ball (pre x)] at hy
    obtain ⟨lt,_,e⟩ := (act _ _ hy).2 i hi
    exact ⟨lt,e⟩

theorem Script.visits_le (R : Script T s k f) :
    ∃ v : Fin k → ℤ_[p] → ℤ_[p], (∀ j, Isometry (v j)) ∧
      ∀ (x : ℤ_[p]) (P : Set ℤ_[p]), visits (R.word x) x P ≤
        (Finset.univ.filter fun i => v i x ∈ P).card := by
  obtain ⟨v,met,run⟩ := R.slots
  refine ⟨fun i => v i.val,fun i => met _,fun x P => ?_⟩
  obtain ⟨a,inj,t⟩ := run x
  have q := t x rfl
  let s' := Finset.range ((R.word x).len+1) |>.filter fun i => (R.word x).atTime i x ∈ P
  have hi (i) (e : i ∈ s') : i ≤ (R.word x).len :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp e).1)
  refine Finset.card_le_card_of_injOn (fun i : ℕ => if e : i ∈ s' then
    (⟨a i,(q i (hi i e)).1⟩ : Fin k) else ⟨_,(q 0 (Nat.zero_le _)).1⟩) ?_ ?_
  · intro i e
    have t := (Finset.mem_filter.mp (show i ∈ s' from e)).2
    rw [(q i (hi i e)).2] at t
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; rw [dite_eq_left (show i ∈ s' from e)]; exact t⟩
  · intro i ei j ej eq
    dsimp only at eq
    rw [dite_eq_left (show i ∈ s' from ei),dite_eq_left (show j ∈ s' from ej)] at eq
    exact inj (hi i ei) (hi j ej) (congrArg Fin.val eq)

theorem Move.visits_le (h : Move T P s D f k) :
    ∃ (v : Fin k → ℤ_[p] → ℤ_[p]) (w : ℤ_[p] → Path T), (∀ j, Isometry (v j)) ∧
      (∀ x y, y ∈ ball s x → w x = w y) ∧
      (∀ x, (w x).atTime (w x).len x = f x) ∧
      ∀ (x : ℤ_[p]) (P : Set ℤ_[p]), visits (w x) x P ≤
        (Finset.univ.filter fun i => v i x ∈ P).card := by
  obtain ⟨R,_⟩ := h.choose_script
  obtain ⟨v,met,vis⟩ := R.visits_le
  exact ⟨v,R.word,met,R.same,R.finish,vis⟩

end ExceptionalSets
