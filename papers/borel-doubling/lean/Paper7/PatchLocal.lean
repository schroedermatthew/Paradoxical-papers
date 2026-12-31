import Paper7.PatchLocalTurns

/-!
# Paper 7, §11.1. Prescribed colors and moves on a finite patch

Every tagged occurrence incident to W is a copy of an actual occurrence
of the array. Outside W only the corresponding boundary colors can move.
Unused colors inside the prescribed region are still prescribed in both
directions. This keeps all word evaluations inside the patch consistent.
-/

noncomputable section
open Classical Function Set
open Paper7.Arrows (Rule)
open Paper7.TreeGame (X)
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self)
namespace Paper7.Patch
variable {n : ℕ}

namespace Local
variable (y : T n) (F : Finset (Γ n))

namespace Charts
variable {y F} (D : Charts y F) (u : Rule (X n) n)
  (copy : ∀ a ∈ arrows y F, ∀ x ∈ D.U,
    u (D.s a.1 • x,a.2) = (D.s (physical y a).1 • x,(physical y a).2))

include copy

theorem lift_incident (b : X n × Fin n) (hb : b.1 ∈ D.W ∨ (u b).1 ∈ D.W) :
    ∃ a ∈ arrows y F, ∃ x ∈ D.U, b = (D.s a.1 • x,a.2) := by
  rcases hb with h|h
  · obtain ⟨g,hg,x,hx,he⟩ := D.get h
    exact ⟨(g,b.2),(arrow_iff y F _).mpr (.inl hg),x,hx,Prod.ext he.symm rfl⟩
  · obtain ⟨g,hg,x,hx,he⟩ := D.get h
    let a := (physical y).symm (g,(u b).2)
    have e : physical y a = (g,(u b).2) := Equiv.apply_symm_apply _ _
    have ha : a ∈ arrows y F :=
      (arrow_iff y F a).mpr (.inr (by rw [e]; exact hg))
    refine ⟨a,ha,x,hx,u.injective ?_⟩
    rw [copy a ha x hx,e]
    exact Prod.ext he.symm rfl

theorem routes (b : X n × Fin n) (hb : b.1 ∈ D.W ∨ (u b).1 ∈ D.W) :
    D.turn (D.color b) b.1 = (u b).1 := by
  obtain ⟨a,ha,x,hx,rfl⟩ := D.lift_incident u copy b hb
  rw [copy a ha x hx,D.color_at (endpoints y F ha).1 hx]
  have he : active y F a.1 (y.val a.1 a.2).1 := .inr (.inl ⟨a,ha,rfl,rfl⟩)
  exact D.sends he hx

theorem support (p : X n) (hp : p ∉ D.W) (i) (hi : D.turn i p ≠ p) :
    ∃ b : X n × Fin n, (b.1 = p ∨ (u b).1 = p) ∧
      (b.1 ∈ D.W ∨ (u b).1 ∈ D.W) ∧ D.color b = i := by
  obtain ⟨g,hg,x,hx,rfl⟩ := D.moved hi
  obtain ⟨a,ha,he,hc⟩ := incident y F hg (fun h => hp (D.put h hx))
  refine ⟨(D.s a.1 • x,a.2),?_,?_,(D.color_at (endpoints y F ha).1 hx a.2).trans hc⟩
  · rw [copy a ha x hx]
    exact he.imp (fun h => by rw [h]) (fun h => by rw [h])
  · rw [copy a ha x hx]
    exact ((arrow_iff y F _).mp ha).imp (fun h => D.put h hx) (fun h => D.put h hx)

theorem read_patch (g) (hg : g ∈ F) (x) (hx : x ∈ D.U) :
    D.s g • x ∈ D.W ∧ (∀ j, D.color (D.s g • x,j) = (y.val g j).1) ∧
      (∀ j, (u (D.s g • x,j)).2 = (y.val g j).2) ∧
      ∀ i, g * step n i ∈ F → D.turn i (D.s g • x) = D.s (g * step n i) • x := by
  refine ⟨D.put hg hx,D.color_at (subset_vertices y F hg) hx,fun j => ?_,
    fun i h => D.sends (.inl ⟨hg,h⟩) hx⟩
  exact congrArg Prod.snd (copy (g,j) ((arrow_iff y F _).mpr (.inl hg)) x hx)

end Charts
end Local

/-- Supply the finite data needed for an arbitrary prescribed cylinder of arrays. -/
theorem local_rule (y : T n) (F : Finset (Γ n)) :
    ∃ (A : Finset (Γ n × Fin n)) (V : Finset (Γ n)), F ⊆ V ∧
    ∀ (U : Set (X n)) (s : Γ n → Γ n) (u : Rule (X n) n),
      IsOpen U →
      (∀ g ∈ V, ∀ h ∈ V, ∀ x ∈ U, ∀ z ∈ U, s g • x = s h • z → g = h) →
      (∀ a ∈ A, ∀ x ∈ U,
        u (s a.1 • x,a.2) = (s (physical y a).1 • x,(physical y a).2)) →
      ∃ (W : Set (X n)) (c : X n × Fin n → Alphabet n)
        (r : Alphabet n → X n → X n) (S : Finset (Γ n)),
        MeasurableSet W ∧ Measurable c ∧ (∀ i, Measurable (r i)) ∧
        (∀ i, Involutive (r i)) ∧ (∀ x, r 0 x = x) ∧
        (∀ a : X n × Fin n, (a.1 ∈ W ∨ (u a).1 ∈ W) → r (c a) a.1 = (u a).1) ∧
        (∀ x, x ∉ W → ∀ i, r i x ≠ x → ∃ a : X n × Fin n,
          (a.1 = x ∨ (u a).1 = x) ∧ (a.1 ∈ W ∨ (u a).1 ∈ W) ∧ c a = i) ∧
        (∀ i x, Lists.Allowed S x (r i x)) ∧
        ∀ g ∈ F, ∀ x ∈ U, s g • x ∈ W ∧
          (∀ j, c (s g • x,j) = (y.val g j).1) ∧
          (∀ j, (u (s g • x,j)).2 = (y.val g j).2) ∧
          ∀ i, g * step n i ∈ F → r i (s g • x) = s (g * step n i) • x := by
  refine ⟨Local.arrows y F,Local.vertices y F,Local.subset_vertices y F,?_⟩
  intro U s u ho hd hc
  let D : Local.Charts y F := ⟨U,s,ho,hd⟩
  exact ⟨D.W,D.color,D.turn,D.moves,D.W_borel,D.color_borel,D.turn_borel,D.invol,
    D.zero,D.routes u hc,D.support u hc,D.allowed,D.read_patch u hc⟩

end Paper7.Patch
