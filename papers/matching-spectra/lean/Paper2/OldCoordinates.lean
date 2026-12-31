import Paper2.OldTotals
import Paper2.TerminalCells

/-! §6.2, equation (3) in a single rational coordinate. -/

noncomputable section
open Classical
namespace Paper2.Rooted.Rows
variable {d m : ℕ} {γ δ : Type} (hd : 2 ≤ d) (hm : 0 < m) (n : γ → ℕ) (g : δ → ℕ)
local notation "W" => Sum.elim n g
local notation "L" => layered W hd hm

/-- The row realizing the terminal masses of the coordinate F. -/
def coordinateRow (a : Fin d) (F : Fin d → δ → ℕ) (hF : ∑ i, F i = g) : Row d W where
  color := Fin.castSucc
  vector i := Sum.elim (if i = a then n else 0) (F i)
  distinct := Fin.castSucc_injective _
  sum := by
    funext b
    rw [Finset.sum_apply]
    cases b with
    | inl j => simp [ite_apply]
    | inr j => simpa [Finset.sum_apply] using congrFun hF j

/-- The terminal deficit counts multiplicities, including repetitions of
the same last block. Every terminal in the support uses the priority color. -/
theorem coordinate_totals [Finite γ] [Finite δ] (hd' : 3 ≤ d)
    (F : Fin d → δ → ℕ) (hF : ∑ i, F i = g) :
    ∃ μ : Set (L).rules.Full → ℚ, ClopenCharge μ ∧
      (∀ i U, IsClopen U → μ U = μ ((L).graph.turn i '' U)) ∧
      μ (L).graph.leftᶜ - μ (L).graph.left = 1 ∧
      ∀ (c : Fin (d+1)) (z : δ → ℕ), μ (cell hd hm n g c z) =
        if c = Fin.last d then occurrences F z else 0 := by
  let R := coordinateRow n g ⟨0,by omega⟩ F hF
  obtain ⟨μ,hμ,hi,hs,ht⟩ := old_totals W hd hm R
  refine ⟨μ,hμ,hi,hs,fun c z => ?_⟩
  let p (i : Fin d) := Fin.last d = c ∧ F i = z
  have hp : ∀ x ∈ terminal W hd hm, ((L).state x).2 = R →
      (x ∈ cell hd hm n g c z ↔ p (((L).state x).1.pivot hd)) := by
    intro x hx he
    have hmiss : x ∉ (L).graph.active (Fin.last d) := by
      intro h
      obtain ⟨i,hi⟩ := active_color W hd hm x (Fin.last d) h
      rw [he] at hi
      exact Fin.castSucc_ne_last i hi
    have hχ := priority W hd hm hd' x hmiss
    change (x ∈ terminal W hd hm ∧ reserve W hd hm ((L).state x) = c ∧
      (fun j => deficit W hd hm x (.inr j)) = z) ↔ _
    rw [and_iff_right hx,hχ]
    have hv : (fun j => deficit W hd hm x (.inr j)) = F (((L).state x).1.pivot hd) := by
      funext j
      rw [deficit,ite_eq_left hx,he]
      rfl
    rw [hv]
  rw [ht (cell hd hm n g c z) (fun _ h => h.1) p hp]
  by_cases he : c = Fin.last d
  · subst c
    simp [p,occurrences,Finset.sum_boole]
  · simp [p,he,Ne.symm he]

end Paper2.Rooted.Rows
