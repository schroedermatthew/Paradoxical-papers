import Paper7.RecurrentExteriorBoard

/-! # Paper 7 §6.1. Simultaneous replay on all exterior branches

For the center view we code even the ignored coordinates on the far side
of the cut. They too are already known. The strict cost inequality works
whether the observation lies in this branch or in a different branch.
-/

noncomputable section
open Function Set Classical Paper2.EdgeGame
namespace Paper7.Recurrent.Game
variable {n : ℕ} {V : Finset Γ}

namespace Replay

def splice (n : ℕ) (c : Connected V) (z : Raw) (u : Play (Boundary V → ℕ)) : Raw := fun p =>
  if h : p.1 ∈ V then z p else
    let b := (Boundary.exists_outer c h).choose
    read n (branch u b) (b.tip⁻¹ * p.1,p.2)

theorem interior (c : Connected V) (z : Raw) (u : Play (Boundary V → ℕ)) (v : Γ)
    (hv : v ∈ V) (i : ℕ) : splice n c z u (v,i) = z (v,i) := dite_eq_left hv

theorem exterior (c : Connected V) (z : Raw) (u : Play (Boundary V → ℕ)) {b : Boundary V}
    {v : Γ} (hv : b.outer v) (i : ℕ) :
    splice n c z u (v,i) = read n (branch u b) (b.tip⁻¹ * v,i) := by
  have out := Boundary.away c hv
  have e := Boundary.unique c (Boundary.exists_outer c out).choose_spec hv
  simp only [splice,dite_eq_right out,e]

def pad {r : ℕ} (t : Fin r → Boundary V → ℕ) : Play (Boundary V → ℕ) :=
  fun k => if h : k < r then t ⟨k,h⟩ else fun _ => 0

theorem known (c : Connected V) (z : Raw) (u : Play (Boundary V → ℕ)) (b : Boundary V)
    (r : ℕ) (p : Round n r) :
    translate (splice n c z (pad (before u r))) b.base p.val =
      translate (splice n c z u) b.base p.val := by
  obtain ⟨⟨v,i⟩,h⟩ := p
  change reveal n v i ≤ r at h
  change splice n c z _ (b.base * v,i) = splice n c z u (b.base * v,i)
  by_cases inside : b.base * v ∈ V
  · rw [interior _ _ _ _ inside,interior _ _ _ _ inside]
  obtain ⟨d,hd⟩ := Boundary.exists_outer c inside
  have lt : reveal n (d.tip⁻¹ * (b.base * v)) i < r := by
    have e := Nat.add_lt_add_right (d.earlier n (d.covers c b.base_mem) hd) (plan n i).length
    rw [inv_mul_cancel_left] at e
    exact e.trans_le h
  rw [exterior _ _ _ hd,exterior _ _ _ hd]
  simp only [read,branch,pad,dite_eq_left lt,before]

def view (n : ℕ) (c : Connected V) (z : Raw) : View (Boundary V) ℕ := fun b r t =>
  stream n (translate (splice n c z (pad t)) b.base) r

theorem exact_view (c : Connected V) (z : Raw) (u : Play (Boundary V → ℕ)) (b : Boundary V) :
    center (view n c z) u b = stream n (translate (splice n c z u) b.base) := by
  funext r
  exact congrArg (encode n r) (funext (known c z u b r))

theorem replay (c : Connected V) (z : Raw) (u : Play (Boundary V → ℕ)) (b : Boundary V) :
    join n b.slot (center (view n c z) u b) (branch u b) =
      translate (splice n c z u) b.base := by
  rw [exact_view]
  funext p
  obtain ⟨v,i⟩ := p
  by_cases h : Away b.slot v
  · simp only [join,ite_eq_left h,read_stream]
  have outside : b.outer (b.base * v) := by
    rw [b.opposite,Boundary.inner,inv_mul_cancel_left]
    exact h
  simp only [join,ite_eq_right h,translate,exterior _ _ _ outside]
  rw [Boundary.tip,mul_inv_rev,mul_assoc,inv_mul_cancel_left,edge_rev]

end Replay

theorem simultaneous_join (c : Connected V) (z : Raw) (τ : Boundary V → Second ℕ) :
    ∃ x : Raw, (∀ v ∈ V, ∀ i, x (v,i) = z (v,i)) ∧
      ∀ b : Boundary V, ∃ u : Play ℕ, join n b.slot u (againstFirst (τ b) u) =
        translate x b.base := by
  obtain ⟨u,reply⟩ := join_second (Replay.view n c z) τ
  refine ⟨Replay.splice n c z u,Replay.interior _ _ _,fun b => ⟨center (Replay.view n c z) u b,?_⟩⟩
  rw [← reply]
  exact Replay.replay _ _ _ _

end Paper7.Recurrent.Game