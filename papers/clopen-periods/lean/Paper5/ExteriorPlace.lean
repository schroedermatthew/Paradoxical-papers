import Paper5.ExteriorPack
import Paper5.ExteriorHistory
import Paper5.ExteriorRetained
import Paper5.ShapeGreedy

/-!
# Recurrence of every surviving binary pattern (§13.2)

The two quarter-unit losses in §12.1 are spent separately. Each
successor uses half the unspent first allowance for its new scale.
The second allowance is used by the simultaneous packing estimate.
-/

noncomputable section
namespace Paper5.Exterior
open Classical Reduction Reduction.Shapes Cayley
open scoped Grove

variable {G : Type} [Group G] {k : ℕ} (d : Basis G k) (D : Proper d.S)

def packings : Set (Stage d.S k 1) :=
  {A | ∃ J F n, Packed d D J F n ∧ A = packing d D J F n}

theorem packings_nonempty [Countable G] [Infinite G] (hk : 2 ≤ k) :
    (packings d D).Nonempty := by
  have : Nonempty (ColorSpace G) := (ColorSpace.universal G).1
  let J : ℕ → Shape G := fun _ => ⟨∅,∅,0,0,0,0,0,0,0⟩
  let F : ℕ → Space d.S k 1 := fun _ => (blank d hk).complete (Classical.arbitrary _)
  refine ⟨_,J,F,0,⟨?_,?_,?_,?_⟩,rfl⟩
  · constructor <;> simp
  · constructor <;> simp
  · norm_num [loss]
  · simp

theorem packings_advances : Advances (packings d D) := by
  rintro _ ⟨J,F,n,h,rfl⟩ O ho ⟨f,hfo,hf,hb⟩
  let l₀ := 2*((k:ℝ)+3)-3
  have hl : l₀ < 1 * (2*((k:ℝ)+3)-2) := by unfold l₀; linarith
  have hp : 0 < margin k := by unfold margin; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd : margin k + loss J n ≤ l₀ := by unfold margin l₀; linarith [h.small]
  obtain ⟨B,Λ,m,hm,hw,_,_,_,cov,make⟩ :=
    prepare_stage d.symm (by norm_num) d.expansion h.ready hl hp hd ho.isOpen hf hfo
  let δ := (1/4 - loss J n)/2
  have hδ : 0 < δ := by unfold δ; linarith [h.small]
  obtain ⟨K,L,hr,e,e',hB,hΛ,hf',ed,_,_,sub,hit⟩ := make δ hδ 0 0
  have new : Packed d D K L (n+1) := by
    refine ⟨hr,h.history.succ e e' hB hΛ hf' cov hm hw,?_,?_⟩
    · rw [loss_succ e ed]
      unfold δ
      linarith [h.small]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [e' _ lt]
        exact h.bits _ lt
      · rw [hf']
        exact hb
  refine ⟨_,⟨K,L,n+1,new,rfl⟩,fun x hx => ⟨sub hx.1,hx.2⟩,fun x hx => ?_⟩
  obtain ⟨g,_,hg⟩ := hit x hx.1
  exact ⟨g,hg⟩

theorem placement (G : Type) [Group G] [Countable G] [Infinite G] : Placement G := by
  intro φ inj k hk
  let d := basis φ inj k
  obtain ⟨D⟩ := metric d.S
  refine ⟨packings d D,packings_nonempty d D hk,packings_advances d D,?_⟩
  rintro _ ⟨J,F,n,h,rfl⟩
  have palette : Palettes G (ColorSpace G) := by
    intro T ht h1 hs
    let i : ColorIndex G := ⟨T,ht,h1,hs⟩
    exact ⟨fun u => u i,continuous_apply i,fun _ _ => rfl⟩
  obtain ⟨P,pl,cp,ep⟩ := greedy_place_with (G := G) (Z := ColorSpace G) ColorSpace.free palette h.ready h.history
  exact ⟨packing_closed d D J F n,fun _ hx => hx.2,h.accepted hk P pl cp ep⟩

end Paper5.Exterior
