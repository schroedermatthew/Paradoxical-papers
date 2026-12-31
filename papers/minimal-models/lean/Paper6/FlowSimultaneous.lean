import Paper6.FlowCrossing

/-! # §9.4. Simultaneous insertions and the uniform short-path bound

The graph stays fixed at a base point. Values are pasted by initial vertex
of each traversal. Separation prevents any discrepancy between its two ends.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Paper5.Reduction

variable {V E : Type} (G : Network V E)

/-- Only the metric properties used by §9.4. -/
structure Dist where
  d : V → V → ℕ
  refl : ∀ v, d v v = 0
  symm : ∀ v w, d v w = d w v
  tri : ∀ v u w, d v w ≤ d v u + d u w
  edge : ∀ v w, G.adj v w → d v w ≤ 1

/-- Equality of all protection and outgoing traversal records at v. -/
def agree (P Q : Set V) (f g : E → ℤ) (v : V) :=
  (v ∈ P ↔ v ∈ Q) ∧ ∀ e, G.src e = v → f e = g e

namespace Dist
variable {G} (D : G.Dist) {p : ℕ} {v w : V} {C : ℤ} {P Q : Set V} {f g : E → ℤ}

theorem distance (h : Reach G.adj p v w) : D.d v w ≤ p := by
  induction p generalizing w with
  | zero => rw [show v = w from h,D.refl]
  | succ n ih =>
    rcases h with h | ⟨u,h,e⟩
    · exact (ih h).trans (Nat.le_succ _)
    exact (D.tri _ u _).trans (Nat.add_le_add (ih h) (D.edge _ _ e))

theorem keep (h : Reach (G.free C P f) p v w)
    (a : ∀ x, D.d v x ≤ p → G.agree Q P g f x) :
    Reach (G.free C Q g) p v w := by
  induction p generalizing w with
  | zero => exact h
  | succ n ih =>
    have b (x) (hx : D.d v x ≤ n) := a x (hx.trans (Nat.le_succ _))
    rcases h with h | ⟨u,h,e⟩
    · exact .inl (ih h b)
    have du := D.distance (h.map (fun _ _ => G.free_adj C P f))
    have dw := (D.tri v u w).trans (Nat.add_le_add du (D.edge u w (G.free_adj C P f e)))
    obtain ⟨hu,hw,t,es,ed,lt⟩ := e
    exact (ih h b).next ⟨fun i => hu ((b u du).1.mp i),fun i => hw ((a w dw).1.mp i),
      t,es,ed,lt_of_eq_of_lt ((b u du).2 t es) lt⟩

/-- Agreement at a vertex and all its neighbors preserves skew symmetry
and the divergence at this vertex. -/
theorem local_solution {x : V} {k : ℤ} (hf : G.valid C f) (hd : G.divergence f x = k)
    (ha : ∀ y, D.d x y ≤ 1 → G.agree Q P g f y) :
    G.divergence g x = k ∧ ∀ e, G.src e = x → |g e| ≤ C ∧ g (G.rev e) = -g e := by
  have h := ha x (by simp [D.refl])
  constructor
  · exact (Finset.sum_congr rfl fun e he => h.2 _ ((G.mem _ _).mp he)).trans hd
  intro e he
  have h' := ha (G.dst e) (D.edge _ _ ⟨e,he,rfl⟩)
  rw [h.2 _ he,h'.2 (G.rev e) rfl]
  exact hf _

variable (S : Set V) (ρ : ℕ) (P : Set V) (f : E → ℤ) (A : V → Set V) (u : V → E → ℤ)

/-- The pasted values read the single insertion from the unique center
whose ball contains the vertex, and the old values elsewhere. -/
def pasted (Q : Set V) (g : E → ℤ) : Prop :=
  (∀ x, (∀ y ∈ S, ρ < D.d x y) → G.agree Q P g f x) ∧
  ∀ x y, y ∈ S → D.d x y ≤ ρ → G.agree Q (A y) g (u y) x

/-- (M4) for the simultaneous insertion, together with the flow equations.
The bound p is the old extended bound from (21). The bound p' is needed
only at the finitely many sites near a single insertion. -/
theorem simultaneous {Q : Set V} {g : E → ℤ} {m p p' : ℕ} {k C : ℤ}
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2*ρ + p+p'+2*(m+1) < D.d a b)
    (old : G.valid C f) (oldDiv : ∀ x, G.divergence f x = k)
    (oldPath : ∀ x ∉ P, ∀ y ∉ P, Reach G.adj (m+1) x y → Reach (G.free C P f) p x y)
    (single : ∀ a ∈ S, G.valid C (u a)) (div : ∀ a ∈ S, ∀ x, G.divergence (u a) x = k)
    (near : ∀ a ∈ S, ∀ x ∉ A a, D.d x a ≤ ρ+p+(m+1) → ∀ y ∉ A a,
      Reach G.adj (m+1) x y → Reach (G.free C (A a) (u a)) p' x y)
    (away : ∀ a ∈ S, ∀ x, ρ < D.d x a → G.agree P (A a) f (u a) x)
    (glue : D.pasted S ρ P f A u Q g) :
    G.valid C g ∧ (∀ x, G.divergence g x = k) ∧ G.short C Q g m (max p p') := by
  have localOld (x) (hx : ∀ a ∈ S, ρ+p+(m+1) < D.d x a)
      (y) (hy : D.d x y ≤ p+(m+1)) : G.agree Q P g f y := by
    apply glue.1
    intro a ha
    have := D.tri x y a
    have := hx a ha
    omega
  have localNew (x a) (ha : a ∈ S) (hx : D.d x a ≤ ρ+p+(m+1))
      (y) (hy : D.d x y ≤ p'+(m+1)) : G.agree Q (A a) g (u a) y := by
    by_cases h : D.d y a ≤ ρ
    · exact glue.2 y a ha h
    have outside : ∀ b ∈ S, ρ < D.d y b := by
      intro b hb
      by_cases eq : a = b
      · subst b; omega
      have h1 := sep a ha b hb eq
      have h2 := D.tri a x b
      have h3 := D.tri x y b
      rw [D.symm a x] at h2
      omega
    have old' := glue.1 y outside
    have single' := away a ha y (outside a ha)
    exact ⟨old'.1.trans single'.1,fun e he => (old'.2 _ he).trans (single'.2 e he)⟩
  have ok (x) : G.divergence g x = k ∧ ∀ e, G.src e = x → |g e| ≤ C ∧ g (G.rev e) = -g e := by
    by_cases close : ∃ a ∈ S, D.d x a ≤ ρ+p+(m+1)
    · obtain ⟨a,ha,hx⟩ := close
      exact D.local_solution (single _ ha) (div _ ha x) (fun y hy => localNew x a ha hx y (by omega))
    push Not at close
    exact D.local_solution old (oldDiv x) (fun y hy => localOld x close y (by omega))
  refine ⟨fun e => (ok _).2 e rfl,fun x => (ok x).1,?_⟩
  intro x hx y hy hxy
  have d := D.distance hxy
  by_cases close : ∃ a ∈ S, D.d x a ≤ ρ+p+(m+1)
  · obtain ⟨a,ha,hc⟩ := close
    have r := localNew x a ha hc
    have ax : x ∉ A a := fun h => hx ((r x (by simp [D.refl])).1.mpr h)
    have ay : y ∉ A a := fun h => hy ((r y (by omega)).1.mpr h)
    exact (D.keep (near a ha x ax hc y ay hxy) (fun z hz => r z (by omega))).mono (le_max_right _ _)
  push Not at close
  have r := localOld x close
  have ax : x ∉ P := fun h => hx ((r x (by simp [D.refl])).1.mpr h)
  have ay : y ∉ P := fun h => hy ((r y (by omega)).1.mpr h)
  exact (D.keep (oldPath x ax y ay hxy) (fun z hz => r z (by omega))).mono (le_max_left _ _)

end Dist
end Paper6.Flow.Network
