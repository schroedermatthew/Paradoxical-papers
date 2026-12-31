import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option

/-! §8.4. The port argument of Paper 5 §2.3, for labeled targets.
Use two bounded searches, one forward from unmatched vertices and
one backward from available ports. A vertex can be reassigned if
the two distances add up to at most the current bound. -/

open Filter
open scoped Classical
noncomputable section
namespace Paper8.Fiber.Selection
variable {V : Type} [TopologicalSpace V]

/-- Bundle finitely many clopen tests. -/
lemma vector_lc {I A : Type} [Finite I] (f : V → I → A)
    (h : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun x => (eventually_all.mpr (fun i => (h i).eventually_eq x)).mono
    (fun _ h => funext h)

lemma exists_lc {I : Type} [Finite I] (f : V → I → Prop)
    (h : ∀ i, IsLocallyConstant (fun x => f x i)) :
    IsLocallyConstant (fun x => ∃ i, f x i) :=
  (vector_lc f h).comp (fun q => ∃ i, q i)

abbrev Port := Fin 3

structure Graph (V : Type) [TopologicalSpace V] where
  edge : V → Port → V → Port → Prop
  flip : ∀ {x i y j}, edge x i y j → edge y j x i
  unique : ∀ {x i y j z k}, edge x i y j → edge x i z k → y = z ∧ j = k
  bit : V → Port → Bool
  opposite : ∀ {x i y j}, edge x i y j → bit x i ≠ bit y j
  bit_lc : ∀ i, IsLocallyConstant (fun x => bit x i)
  across : ∀ i (A : V → Port → Prop), (∀ j, IsLocallyConstant fun y => A y j) →
    IsLocallyConstant fun x => ∃ y j, edge x i y j ∧ A y j

namespace Graph

structure State (G : Graph V) where
  uses : V → Port → Prop
  localTest : ∀ i, IsLocallyConstant (fun v => uses v i)
  single : ∀ {v i j}, uses v i → uses v j → i = j
  valid : ∀ {x i y j}, G.edge x i y j → uses x i → ¬ uses y j

namespace State
variable {G : Graph V} (M : State G)

def idle (x : V) := ¬∃ i, M.uses x i

def vacant (x : V) (i : Port) := ¬ M.uses x i ∧ ¬∃ y j, G.edge x i y j ∧ M.uses y j

def ball : ℕ → V → Prop
  | 0 => M.idle
  | d+1 => fun x => M.idle x ∨ ∃ i, M.uses x i ∧ ∃ y j, G.edge x i y j ∧ ball d y

lemma ball_mono {d : ℕ} {x : V} (h : M.ball d x) : M.ball (d+1) x := by
  induction d generalizing x with
  | zero => exact Or.inl h
  | succ d ih =>
    rcases h with h|⟨i,u,y,j,e,t⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,u,y,j,e,ih t⟩

lemma prev {d : ℕ} {x y i j} (h : M.ball (d+1) x) (u : M.uses x i)
    (e : G.edge x i y j) : M.ball d y := by
  rcases h with h|⟨k,v,z,l,f,t⟩
  · exact (h ⟨i,u⟩).elim
  · obtain rfl := M.single v u
    exact (G.unique f e).1 ▸ t

lemma ball_lc (d : ℕ) : IsLocallyConstant (M.ball d) := by
  have h : IsLocallyConstant M.idle := (exists_lc M.uses M.localTest).comp Not
  induction d with
  | zero => exact h
  | succ d ih =>
    unfold ball
    exact h.comp₂ (exists_lc _ fun i => (M.localTest i).comp₂
      (G.across i (fun y _ => M.ball d y) (fun _ => ih)) And) Or

lemma vacant_lc (i : Port) : IsLocallyConstant fun v => M.vacant v i :=
  (M.localTest i).comp₂ (G.across i M.uses M.localTest) (fun a b => ¬a ∧ ¬b)

variable (b : Bool)

/-- Backward search. The base layer consists of vacant ends of bit b. -/
def route : ℕ → V → Port → Prop
  | 0 => fun x i => M.vacant x i ∧ G.bit x i = b
  | n+1 => fun x i => ∃ y j, G.edge x i y j ∧ M.uses y j ∧ ∃ k, route n y k

lemma route_lc (n : ℕ) (i) : IsLocallyConstant fun x => M.route b n x i := by
  induction n generalizing i with
  | zero => exact (M.vacant_lc i).comp₂ (G.bit_lc i) fun a t => a ∧ t = b
  | succ n ih =>
    exact G.across i _ fun j => (M.localTest j).comp₂ (exists_lc _ ih) And

variable (d : ℕ)

def offered (x : V) (i : Port) :=
  ∃ n : Fin (d+1), M.ball (d - n.val) x ∧ M.route b n.val x i

def active (x : V) := ∃ i, M.offered b d x i

lemma offered_lc (i) : IsLocallyConstant fun x => M.offered b d x i :=
  exists_lc _ fun n => (M.ball_lc _).comp₂ (M.route_lc b n.val i) And

lemma alternatives {x i} (h : M.offered b d x i) :
    M.vacant x i ∧ G.bit x i = b ∨
    ∃ y j, G.edge x i y j ∧ M.uses y j ∧ M.active b d y := by
  obtain ⟨⟨n,hn⟩,hx,r⟩ := h
  change M.ball (d-n) x at hx
  cases n with
  | zero => exact Or.inl r
  | succ n =>
    obtain ⟨y,j,e,u,k,t⟩ := r
    refine Or.inr ⟨y,j,e,u,k,⟨n,by omega⟩,?_,t⟩
    change M.ball (d-n) y
    rw [show d - n = d - (n+1) + 1 by omega]
    exact Or.inr ⟨j,u,x,i,G.flip e,hx⟩

lemma different {x i} (h : M.offered b d x i) : ¬ M.uses x i := by
  rcases M.alternatives b d h with ⟨h,_⟩|⟨y,j,e,u,_⟩
  · exact h.1
  · exact M.valid (G.flip e) u

lemma backward {x y i j} (e : G.edge x i y j) (u : M.uses y j)
    (h : M.active b d y) : M.active b d x := by
  obtain ⟨k,⟨n,hn⟩,t,r⟩ := h
  change M.ball (d-n) y at t
  have hlt : n < d := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad] at t
    exact t ⟨j,u⟩
  rw [show d - n = d - (n+1) + 1 by omega] at t
  exact ⟨i,⟨n+1,by omega⟩,M.prev t u (G.flip e),y,j,e,u,k,r⟩

end State
end Graph
end Paper8.Fiber.Selection
