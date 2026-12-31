import Paper7.NetworkAlternating
import Paper7.BarrierRegular

/-! # Paper 7, §14.1. Forcing the good incoming arrows

A compression supplies a bounded Borel signed flow and a Borel choice
of a shortest step at each covered vertex. A second-player denial would
contradict the two-rooting balance of Network.reserve. -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Classical Set Function
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame
variable {n : ℕ}

/-- The first allowed color, in the order of the palette. -/
theorem least_available (P : Palette n → X n → Prop)
    (hm : ∀ i, MeasurableSet {x | P i x}) (he : ∀ x, ∃ i, P i x) :
    ∃ g : X n → Palette n, (∀ x, P (g x) x) ∧ (∀ x i, P i x → g x ≤ i) ∧
      ∀ i, MeasurableSet {x | g x = i} := by
  let F x := Finset.univ.filter fun i => P i x
  have hn (x) : (F x).Nonempty := by
    obtain ⟨c,hc⟩ := he x
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  let g := fun x => (F x).min' (hn x)
  have hg (x) : P (g x) x := (Finset.mem_filter.mp ((F x).min'_mem (hn x))).2
  have small (x i) (h : P i x) : g x ≤ i :=
    Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨g,hg,small,fun c => ?_⟩
  have eq : {x | g x = c} = {x | P c x} ∩ ⋂ j, ⋂ (_ : j < c), {x | P j x}ᶜ := by
    ext x
    simp only [mem_inter_iff,mem_iInter,mem_compl_iff,mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨hg x,fun j hj h => hj.not_ge (small _ _ h)⟩
    · rintro ⟨hc,h⟩
      exact le_antisymm (small _ _ hc) (le_of_not_gt fun ht => h _ ht (hg x))
  rw [eq]
  exact (hm _).inter (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (hm _).compl)

def GoodEdge (p : EdgeField n) (g : X n → Palette n) (i : Palette n) (y : X n) :=
  0 < p i y ∨ (p i y = 0 ∧ g (turn i y) = i)

variable [NeZero n]

theorem force_good (p : EdgeField n) (d : X n → ℕ) (g : X n → Palette n)
    (hp : ∀ c, Measurable (p c)) (hg : ∀ c, MeasurableSet {x | g x = c})
    (nonneg : ∀ x, 0 ≤ div p x) (closer : ∀ x, div p x = 0 → d (turn (g x) x) < d x)
    (c : Palette n) :
    ∃ σ : First ℕ, ∀ b, GoodEdge p g c (head c (againstSecond σ b) b) := by
  let P := fun z : PairPlay => GoodEdge p g c (head c z.1 z.2)
  have hm : MeasurableSet {z | P z} := by
    have m := (hp c).comp (measurable_head c)
    exact (measurableSet_lt measurable_const m).union
      ((measurableSet_eq_fun m measurable_const).inter
        ((hg c).preimage ((continuous_turn c).measurable.comp (measurable_head c))))
  rcases determined false P hm with win|⟨τ,hτ⟩
  · exact win
  obtain ⟨a,ha⟩ := Network.reserve c τ p d g nonneg closer
    (fun a => le_of_not_gt fun h => hτ a (.inl h))
  exact (hτ a (.inr ha)).elim

/-- A single nearest-omission rule works in all the games. On omitted
vertices we give it an incoming color, so it marks no outgoing edge. -/
theorem compression_boundary (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ a ∈ S, a • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) :
    ∃ (p : EdgeField n) (g : X n → Palette n),
      (∀ i, Measurable (p i)) ∧ (∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B) ∧
      (∀ x, div p x = if x ∈ range f then 0 else 1) ∧
      (∀ i, MeasurableSet {x | g x = i}) ∧
      (∀ x, x ∉ range f → g x ∈ (star x).inc) ∧
      (∀ x, x ∈ range f → h.dist (turn (g x) x) < h.dist x ∧
        ∀ i, h.dist (turn i x) < h.dist x → g x ≤ i) ∧
      ∀ c, ∃ σ : First ℕ, ∀ b, GoodEdge p g c (head c (againstSecond σ b) b) := by
  obtain ⟨p,hp,_,hb,hd⟩ := terminal_field hn f hf hi S move
  have m := omitted_measurable S move hf
  have md := h.measurable m (fun i => (continuous_turn i).measurable)
  let P := fun i x => (x ∉ range f ∧ i ∈ (star x).inc) ∨ h.dist (turn i x) < h.dist x
  have hm (i) : MeasurableSet {x | P i x} :=
    (m.inter ((Set.to_countable {s : Star n | i ∈ s.inc}).measurableSet.preimage
      local_star.continuous.measurable)).union (measurableSet_lt (md.comp (continuous_turn i).measurable) md)
  have he (x) : ∃ i, P i x := by
    by_cases hx : x ∈ range f
    · have pos := Nat.pos_of_ne_zero fun e => (h.zero x).mp e hx
      obtain ⟨i,hi⟩ := h.distance.closer x pos
      exact ⟨i,.inr (by omega)⟩
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (star x).inc.card by rw [Star.sizeIn]; omega)
      exact ⟨i,.inl ⟨hx,hi⟩⟩
  obtain ⟨g,hg,hl,mg⟩ := least_available P hm he
  have lt (x) (hx : x ∈ range f) := (hg x).resolve_left (fun h => h.1 hx)
  refine ⟨p,g,hp,hb,hd,mg,?_,fun x hx => ⟨lt x hx,fun i e => hl x i (.inr e)⟩,
    force_good p h.dist g hp mg (fun x => by rw [hd]; split <;> omega) ?_⟩
  · intro x hx
    refine ((hg x).resolve_right ?_).2
    rw [(h.zero x).mpr hx]
    exact Nat.not_lt_zero _
  intro x eq
  apply lt
  rw [hd] at eq
  split at eq
  · assumption
  · omega

end Paper7.TreeGame
