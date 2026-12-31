import ExceptionalSets.Level

/-! # §4.1. Lemma 5 with a coherent choice of all the words -/

noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {c i : ℕ}

namespace Level
variable (L : Level T β c i)

theorem reversed (b : Bool) (x : ℤ_[p]) :
    (((L.path b true).word (L.endpoint b false x)).edges (L.endpoint b false x)) =
      backwards (((L.path b false).word x).edges x) := by
  cases b
  · change (((L.A.reverse (g := fun z => z-L.d) (fun z => sub_add_cancel z _)).word
      (x+L.d)).edges (x+L.d)) = backwards ((L.A.word x).edges x)
    rw [Script.reverse_edges,add_sub_cancel_right]
  · change (((L.B.reverse L.back).word (L.f x)).edges (L.f x)) =
      backwards ((L.B.word x).edges x)
    rw [Script.reverse_edges,L.B.metric.injective (L.back (L.f x))]

/-- Concatenation of actual ordered edge lists of the four earlier choices.
Consecutive edges retain their common vertex, including repeated visits. -/
def from_level (l : Edges p) :=
  ∃ blocks : List (Edges p), blocks.flatten = l ∧
    ∀ w ∈ blocks, ∃ b r x, w = ((L.path b r).word x).edges x

theorem decompose {l : Edges p} (ok : Assembled L.A.word L.B.word l) :
    L.from_level l := by
  have singleton (b r : Bool) (x : ℤ_[p]) : L.from_level (((L.path b r).word x).edges x) :=
    ⟨[((L.path b r).word x).edges x],by simp,by
      intro w hw
      rw [List.mem_singleton] at hw
      exact ⟨b,r,x,hw⟩⟩
  induction ok with
  | idle => exact ⟨[],rfl,by simp⟩
  | left x => exact singleton false false x
  | right x => exact singleton true false x
  | leftBack x =>
    have e := singleton false true (L.endpoint false false x)
    rw [L.reversed] at e
    exact e
  | rightBack x =>
    have e := singleton true true (L.endpoint true false x)
    rw [L.reversed] at e
    exact e
  | join _ _ ih jh =>
    obtain ⟨v,rfl,h⟩ := ih
    obtain ⟨u,rfl,k⟩ := jh
    refine ⟨v++u,List.flatten_append,?_⟩
    intro w hw
    exact (List.mem_append.mp hw).elim (h w) (k w)

end Level

/-- The data in Level specify the nonzero translation and its valuation,
the affine slope on each ball, and both inverse functions. These same
choices have the visit bound and decompose across successive levels. -/
theorem lemma5_full (u : ℤ_[p]ˣ) (b : ℤ_[p]) (near : β.val ∈ ball 2 1)
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (cv : (β.val-1).valuation = c) :
    ∃ L : ∀ j, Level (normalized u β b) β c j,
      (∀ i, stage c i = c*(4^i-1)/3 ∧
        (budget p c i:ℝ) ≤ Real.exp (gaugeConst p c * Real.sqrt ((stage c i:ℝ)+1)) ∧
        (∀ x, (L i).f '' ball (stage c i) x = ball (stage c i) x) ∧
        ∀ t r, Function.Bijective ((L i).endpoint t r) ∧ Isometry ((L i).endpoint t r) ∧
          (∀ x, (L i).endpoint t (!r) ((L i).endpoint t r x) = x) ∧
          (∀ x y, y ∈ ball (stage c i) x →
            ((L i).path t r).word x = ((L i).path t r).word y) ∧
          ∃ v : Fin (budget p c i) → ℤ_[p] → ℤ_[p], (∀ j, Isometry (v j)) ∧
            ∀ x U, visits (((L i).path t r).word x) x U ≤
              (Finset.univ.filter fun j => v j x ∈ U).card) ∧
      ∀ i t r x, (L i).from_level ((((L (i+1)).path t r).word x).edges x) := by
  obtain ⟨L,assembly⟩ := coherent u b near ord cv
  have nz : β.val-1 ≠ 0 := sub_ne_zero.mpr fun eq =>
    ord 1 one_pos (by rw [pow_one]; exact Units.ext eq)
  have hc : 1 ≤ c := cv ▸ le_trans (by decide : 1 ≤ 2) (val_ge_two near nz)
  refine ⟨L,?_,fun i t r x => (L i).decompose (assembly i t r x)⟩
  intro i
  refine ⟨stage_formula c i,layer_budget hp.out.two_le hc i,(L i).onto_ball,?_⟩
  intro t r
  exact ⟨(L i).bijective t r,((L i).path t r).metric,(L i).inverse t r,
    ((L i).path t r).same,((L i).path t r).visits_le⟩

end ExceptionalSets
