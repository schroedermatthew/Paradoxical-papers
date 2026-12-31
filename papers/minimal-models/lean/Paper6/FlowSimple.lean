import Paper6.FlowAugment

/-! # Augmenting the specified simple path (§9.1)

Keep the traversal list so that parallel edges are distinguishable.
The transfer for arbitrary walks in §9.2 need only preserve the endpoints. -/

noncomputable section
namespace Paper6.Flow.Network
open Classical

variable {V E : Type} (G : Network V E) (C k : ℤ) (P : Set V) (f : E → ℤ)

/-- A simple free path is built by prepending one free traversal.
Its source is a new vertex, distinct from both ends of every later edge. -/
inductive SimpleFree : V → V → List E → Prop
  | stop (v) (out : v ∉ P) : SimpleFree v v []
  | prepend {e : E} {w : V} {l : List E} (out : G.src e ∉ P) (next : G.dst e ∉ P)
      (lt : f e < C) (ne : G.src e ≠ G.dst e)
      (fresh : ∀ d ∈ l, G.src e ≠ G.src d ∧ G.src e ≠ G.dst d)
      (tail : SimpleFree (G.dst e) w l) : SimpleFree (G.src e) w (e :: l)

/-- Add one to each traversal and subtract one from its reverse. -/
def raisePath : List E → E → ℤ
  | [] => f
  | e :: l => G.push (raisePath l) e

theorem raise_support {l : List E} {d : E} (h : f d ≠ G.raisePath f l d) :
    ∃ e ∈ l, d = e ∨ d = G.rev e := by
  induction l with
  | nil => exact (h rfl).elim
  | cons e l ih =>
    by_cases a : f d = G.raisePath f l d
    · exact ⟨e,List.mem_cons_self, G.push_support _ (a ▸ h)⟩
    obtain ⟨t,ht,eq⟩ := ih a
    exact ⟨t,List.mem_cons_of_mem _ ht,eq⟩

/-- §9.1. The actual update on this list stays in bounds. The divergence
gains one at the start and loses one at the end, with no other changes. -/
theorem simple_transfer (hf : G.valid C f) {v w : V} {l : List E}
    (path : G.SimpleFree C P f v w l) :
    G.transfer C k P f v w (G.raisePath f l) := by
  induction path with
  | stop v _ =>
    exact ⟨hf,G.changes_refl P f,fun x => by rw [raisePath]; ring⟩
  | @prepend e w l out next lt ne fresh _ ih =>
    have same : f e = G.raisePath f l e := by
      by_contra h
      obtain ⟨d,hd,eq⟩ := G.raise_support f h
      rcases eq with eq | eq
      · exact (fresh d hd).1 (congrArg G.src eq)
      exact (fresh d hd).2 (congrArg G.src eq)
    rw [raisePath]
    refine ⟨G.push_valid C _ ih.1 (same ▸ lt),
      G.changes_trans P f ih.2.1 (G.push_changes P _ out next ne),fun x => ?_⟩
    rw [G.push_effect,ih.2.2]
    ring

end Paper6.Flow.Network
