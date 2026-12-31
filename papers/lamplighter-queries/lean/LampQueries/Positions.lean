import LampQueries.Words
import LampQueries.Entropy

/-! # §3. Joint translation estimates on W, including retained shape information -/

open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries

def coords (g : W) : ℤ × Lamps := (g.height,g.lamps)

theorem coords_injective : Function.Injective coords := by
  intro x y e
  exact Lamp.ext (Finsupp.ext fun i => congrFun (congrArg Prod.snd e) i) (congrArg Prod.fst e)

namespace Law
variable {α β : Type} [Fintype α] {p : Law α} {n : ℕ} {S : α → β} {g : α → W}

/-- Event formulation of the TV bound. Side information S is unchanged. -/
def Near (p : Law α) (n : ℕ) (S : α → β) (g : α → W) :=
  ∀ j : ℕ, j < n → ∀ r : ℕ, r < n → ∀ A : β → W → Prop,
    p.prob (fun i => A (S i) (g i)) ≤ p.prob (fun i => A (S i) (lampMove j r * g i)) + 1/4

theorem Near.stable (h : p.Near n S g) :
    p.Stable n S (fun i => (g i).height) (fun i => (g i).lamps) := by
  intro j hj r hr A
  have a := h j hj r hr (fun s v => A s v.height v.lamps)
  simp only [mul_height,lamp_add] at a
  simpa only [show (lampMove j r).height = 0 from rfl,zero_add] using a

/-- Lemma 5 with the concrete lamplighter group. The witness length can
be the shortest length, or the length of any spelling of each position. -/
theorem lemma5 (hn : 2 ≤ n) (h : p.Near n S g) (L : α → ℕ)
    (len : ∀ i, HasLength (g i) (L i)) :
    (n/2:ℝ) * Real.log (n/2) ≤ p.gain (pair S g) S ∧
      3*n*((n:ℝ)-1)/16 ≤ p.avg (fun i => (L i:ℝ)) := by
  obtain ⟨a,b⟩ := LampQueries.lemma5 hn h.stable (fun i => (L i:ℝ))
    (fun i => cost_of_word (len i) n)
  refine ⟨?_,b⟩
  have c := p.mass_congr (pair S g) (fun i => (S i,coords (g i)))
    (fun i j => by simp only [pair,Prod.mk.injEq,coords_injective.eq_iff])
  unfold entropy gain at a
  unfold gain
  simp_rw [c]
  exact a

theorem Near.positions (h : p.Near n S g) (hn : 2 ≤ n)
    (K : ℕ) (pos : 0 < K) (size : ∀ s, (possibilities g S s).card ≤ K) :
    (n/2:ℝ) * Real.log (n/2) ≤ Real.log K := by
  have a := h.stable.information hn
  have c := p.mass_congr (pair S g) (fun i => (S i,coords (g i)))
    (fun i j => by simp only [pair,Prod.mk.injEq,coords_injective.eq_iff])
  apply le_trans _ (p.log_bound g S K pos size)
  unfold entropy gain at a
  unfold gain
  simp_rw [c]
  exact a

/-- A fixed finite input set bounds all positions for each fixed shape. -/
theorem Near.fixed (h : p.Near n S g) (hn : 2 ≤ n) (F : Finset W) (hit : ∀ i, g i ∈ F) :
    (n/2:ℝ) * Real.log (n/2) ≤ Real.log F.card := by
  have ne : Nonempty α := by
    by_contra! e
    have a := p.total
    simp at a
  apply h.positions hn _ (card_pos.mpr ⟨_,hit (Classical.arbitrary α)⟩)
  intro s
  apply card_le_card
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact hit i

end Law
end LampQueries
