import LampDimension.Priority

/-! # §4.2. Counting strict minima and ties by finite injections -/

noncomputable section
open scoped Classical
open Finset MeasureTheory
namespace LampDimension.Prio


variable {Y D Ω : Type} {Q : ℕ}

def tally [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ∑ x, Local.bit (P x)

theorem tally_card [Fintype Ω] (P : Ω → Prop) :
    tally P = Nat.card {x // P x} := by
  rw [Nat.card_eq_fintype_card]
  simp only [tally,Local.bit,sum_boole,Fintype.card_subtype]

theorem bit_nonneg (P : Prop) : 0 ≤ Local.bit P := by
  unfold Local.bit
  split <;> simp

theorem tally_nonneg [Fintype Ω] (P : Ω → Prop) : 0 ≤ tally P :=
  sum_nonneg fun _ _ => bit_nonneg _

def wins (O : Finset Y) (e : Y → D) (y : Y) (w : D → Fin Q) :=
  ∀ z ∈ O, z ≠ y → w (e y) < w (e z)

/-- The priority at a tied site is determined by the other site. We can
therefore store one arbitrary new priority there without losing data. -/
theorem tie_bound [Fintype D] (i j : D) (hne : i ≠ j) :
    tally (fun w : D → Fin Q => w i = w j) * Q ≤ Fintype.card (D → Fin Q) := by
  let A := {w : D → Fin Q // w i = w j}
  let save (a : A × Fin Q) := Function.update a.1.val i a.2
  have inj : Function.Injective save := by
    rintro ⟨⟨w,hw⟩,b⟩ ⟨⟨v,hv⟩,c⟩ eq
    change Function.update w i b = Function.update v i c at eq
    have k (x : D) (ne : x ≠ i) : w x = v x := by
      simpa only [Function.update_of_ne ne] using congrFun eq x
    apply Prod.ext
    · apply Subtype.ext
      change w = v
      funext x
      by_cases a : x = i
      · rw [a,hw,hv,k j hne.symm]
      · exact k x a
    · simpa only [Function.update_self] using congrFun eq i
  have c := Fintype.card_le_of_injective save inj
  rw [Fintype.card_prod,Fintype.card_fin] at c
  rw [tally_card]
  rw [← Nat.card_eq_fintype_card (α := A)] at c
  exact_mod_cast c

theorem swap_winner [Fintype D] (Q : ℕ) {O : Finset Y} {e : Y → D}
    (inj : Set.InjOn e ↑O) {x y : Y} (hx : x ∈ O) (hy : y ∈ O) :
    tally (wins (Q := Q) O e x) ≤ tally (wins (Q := Q) O e y) := by
  let v := Equiv.swap (e x) (e y)
  let swap (w : D → Fin Q) := w ∘ v
  have h (w : D → Fin Q) (wx : wins O e x w) : wins O e y (swap w) := by
    intro z hz ne
    change w (Equiv.swap (e x) (e y) (e y)) < w (Equiv.swap (e x) (e y) (e z))
    rw [Equiv.swap_apply_right]
    by_cases a : z = x
    · rw [a,Equiv.swap_apply_left]
      exact wx y hy (by rintro rfl; contradiction)
    · rw [Equiv.swap_apply_of_ne_of_ne (show e z ≠ e x from
        fun t => a (inj hz hx t)) (fun t => ne (inj hz hy t))]
      exact wx z hz a
  let send (w : {w // wins (Q := Q) O e x w}) : {w // wins (Q := Q) O e y w} :=
    ⟨swap w.val,h _ w.prop⟩
  have i : Function.Injective send := by
    intro a b k
    have l : a.val ∘ v = b.val ∘ v := congrArg Subtype.val k
    exact Subtype.ext (v.surjective.injective_comp_right l)
  rw [tally_card,tally_card]
  exact_mod_cast Nat.card_le_card_of_injective send i

theorem symmetric [Fintype D] (Q : ℕ) {O I : Finset Y} {e : Y → D}
    (inj : Set.InjOn e ↑O) (sub : I ⊆ O) {x : Y} (hx : x ∈ O) :
    ∑ y ∈ I, tally (wins (Q := Q) O e y) = I.card * tally (wins (Q := Q) O e x) := by
  have same : ∀ y ∈ I, tally (wins (Q := Q) O e y) = tally (wins (Q := Q) O e x) :=
    fun y hy => le_antisymm (swap_winner Q inj (sub hy) hx) (swap_winner Q inj hx (sub hy))
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul]

end LampDimension.Prio
