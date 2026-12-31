import Paper9.EmbedThicken

/-! Each row has several columns. Saturation by the previous
column is clopen and expands the neighborhood by at most one move.
Two successive radii differ by two, hence a pair one move apart
can be separated in at most one column of a given row. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D E : Subgroup G}

def expand (u : Finset (Row G X E)) (f : X → Prop) (x : X) :=
  f x ∨ ∃ r ∈ u, r.meets f x

theorem expand_lc [ContinuousConstSMul G X] (u : Finset (Row G X E))
    {f : X → Prop} (h : LC f) : LC (expand u f) :=
  h.disj (lc_exists u fun _ _ => Row.meets_lc _ h)

theorem expand_mono {u : Finset (Row G X E)} {x y : X} (f : X → Prop)
    (cover : ∃ r ∈ u, r.active x) (e : ∀ r ∈ u, r.active x → r.E x y)
    (h : expand u f x) : expand u f y := by
  right
  rcases h with h|⟨r,hr,z,hz,hf⟩
  · obtain ⟨r,hr,hx⟩ := cover
    exact ⟨_,hr,x,r.sym (e _ hr hx),h⟩
  exact ⟨r,hr,z,r.trans (r.sym (e _ hr (r.left hz))) hz,hf⟩

namespace Row
variable (r : Row G X D) (a : Bag G D) (u : Finset (Row G X E))
  (m : ∀ t ∈ u, t.M ⊆ a.A)
  (l : ℕ) (h : r.links (a.ball (2*l+1)*a.A*(a.ball (2*l+1))⁻¹))

def zone (j : Fin (l+1)) := expand u (r.near (a.ball (2*j.val)))

include m in
theorem zone_upper (j : Fin (l+1)) {x : X} (e : r.zone a u l j x) :
    r.near (a.ball (2*j.val+1)) x := by
  rcases e with e|⟨t,ht,y,ex,ey⟩
  · exact r.nearer a (Nat.le_succ _) e
  obtain ⟨g,hg,eg⟩ := t.bound _ _ (t.sym ex)
  rw [← eg]
  exact r.farther a ey (m _ ht hg)

variable [ContinuousConstSMul G X]

def cells (j : Fin (l+1)) : Row G X D :=
  (r.thicken a _ (a.ball_sub _) h).restrict (r.zone a u l j)
    (expand_lc _ (r.near_lc _))

include m in
theorem cell_zone (j : Fin (l+1)) (x : X) :
    (r.cells a u l h j).active x ↔ r.zone a u l j x := by
  refine ⟨fun e => e.1,fun e => ?_⟩
  obtain ⟨v,hv,t⟩ := r.nearer a (j := 2*l+1) (by omega) (r.zone_upper a u m l j e)
  exact ⟨e,e,_,hv,_,hv,t⟩

theorem cell_links (j : Fin (l+1)) : (r.cells a u l h j).links a.A :=
  fun g hg x hx hy =>
    ⟨hx.1,hy.1,r.thick_links a _ (a.ball_sub _) h g hg x hx.2.2 hy.2.2⟩

include m in
theorem ramp {i j : Fin (l+1)} (hi : i < j) {g : G} (hg : g ∈ a.A) {x : X}
    (e : (r.cells a u l h i).active x) : (r.cells a u l h j).active (g • x) := by
  apply (r.cell_zone a u m l h j _).mpr
  left
  have t := r.farther a (r.zone_upper a u m l i (x := x) e.1) hg
  exact r.nearer a (by omega) t

end Row
end Paper9.Embed
