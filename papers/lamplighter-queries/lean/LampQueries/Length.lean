import LampQueries.Positions

/-! # §§1 and 3. Every position has a shortest spelling -/

open LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries

def spells (x : W) := ∃ n, HasLength x n

theorem spells_letter (x : W) (h : letters x) : spells x :=
  ⟨1,[x],rfl,by simpa,by simp⟩

theorem spells_one : spells 1 := ⟨0,[],rfl,by simp,rfl⟩

theorem spells.mul {x y : W} (hx : spells x) (hy : spells y) : spells (x*y) := by
  obtain ⟨_,u,rfl,hu,rfl⟩ := hx
  obtain ⟨_,v,rfl,hv,rfl⟩ := hy
  exact ⟨_,u++v,rfl,fun a h => (List.mem_append.mp h).elim (hu a) (hv a),List.prod_append⟩

def move (h : ℤ) : W := ⟨0,h⟩
def inc (i k : ℤ) : W := ⟨Finsupp.single i k,0⟩

theorem spells_move (h : ℤ) : spells (move h) := by
  have a (j k : ℤ) : move (j+k) = move j * move k := by
    apply Lamp.ext <;> simp [move,mul_lamps]
  induction h using Int.induction_on with
  | zero => exact spells_one
  | succ j ih =>
    rw [a]
    exact ih.mul (spells_letter t (Or.inr (Or.inr (.inl rfl))))
  | pred j ih =>
    rw [sub_eq_add_neg,a]
    have e : move (-1) = t⁻¹ := by
      apply Lamp.ext
      · change (0 : ArrayZ) = -translate _ 0
        simp
      · rfl
    rw [e]
    exact ih.mul (spells_letter _ (Or.inr (Or.inr (.inr rfl))))

theorem spells_inc (i k : ℤ) : spells (inc i k) := by
  have a' (j l : ℤ) : inc 0 (j+l) = inc 0 j * inc 0 l := by
    apply Lamp.ext <;> simp [inc,mul_lamps,Finsupp.single_add]
  have z : spells (inc 0 k) := by
    induction k using Int.induction_on with
    | zero =>
      have e : inc 0 0 = 1 := by apply Lamp.ext <;> simp [inc]
      rw [e]; exact spells_one
    | succ j ih =>
      rw [a']
      exact ih.mul (spells_letter a (.inl rfl))
    | pred j ih =>
      rw [sub_eq_add_neg,a']
      have e : inc 0 (-1) = a⁻¹ := by
        apply Lamp.ext
        · change Finsupp.single (0:ℤ) (-1:ℤ) = -translate ((1:ℕ)*(-(0:ℤ))) (Finsupp.single 0 1)
          ext j
          by_cases q : j = 0 <;> simp [q]
        · rfl
      rw [e]
      exact ih.mul (spells_letter _ (.inr (.inl rfl)))
  have e : inc i k = move i * inc 0 k * move (-i) := by
    apply Lamp.ext
    · ext j
      by_cases q : j = i
      · simp [move,inc,mul_lamps,q]
      · have w : -i+j ≠ 0 := by omega
        simp [move,inc,mul_lamps,q,w]
    · simp [move,inc]
  rw [e]
  exact ((spells_move i).mul z).mul (spells_move (-i))

theorem spelling (x : W) : ∃ n, HasLength x n := by
  have all (f : ArrayZ) : spells ⟨f,0⟩ := by
    induction f using Finsupp.induction with
    | zero => exact spells_one
    | single_add i k z _ _ ih =>
      have e : (⟨Finsupp.single i k + z,0⟩ : W) = inc i k * ⟨z,0⟩ := by
        apply Lamp.ext <;> simp [inc,mul_lamps]
      rw [e]
      exact (spells_inc i k).mul ih
  have e : (⟨x.lamps,0⟩ : W) * move x.height = x := by
    apply Lamp.ext <;> simp [move,mul_lamps]
  exact e ▸ (all x.lamps).mul (spells_move x.height)

def wordLength (x : W) := Nat.find (spelling x)

theorem length_spec (x : W) : HasLength x (wordLength x) := Nat.find_spec (spelling x)
theorem length_min (x : W) {n : ℕ} (h : HasLength x n) : wordLength x ≤ n :=
  Nat.find_min' (spelling x) h

theorem lemma5_wordLength {α β : Type} [Fintype α] {p : Law α} {n : ℕ}
    {S : α → β} {g : α → W} (hn : 2 ≤ n) (h : p.Near n S g) :
    (n/2:ℝ)*Real.log (n/2) ≤ p.gain (Law.pair S g) S ∧
      3*n*((n:ℝ)-1)/16 ≤ p.avg (fun i => (wordLength (g i):ℝ)) :=
  Law.lemma5 hn h _ (fun _ => length_spec _)

end LampQueries
