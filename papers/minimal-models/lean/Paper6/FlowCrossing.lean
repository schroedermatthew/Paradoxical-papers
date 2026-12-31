import Paper6.FlowPaths

/-! # §9.1. Uniform short paths imply infinitely many free crossings -/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Paper5.Reduction

variable {V E : Type} (G : Network V E) (C : ℤ) (P : Set V) (f : E → ℤ) (m p : ℕ)

/-- The local requirement (M4) at a single point. -/
def short : Prop :=
  ∀ x ∉ P, ∀ y ∉ P, Reach G.adj (m+1) x y → Reach (G.free C P f) p x y

theorem reach_component {x y : V} {n : ℕ} (h : Reach G.adj n x y) :
    G.component x = G.component y := by
  induction n generalizing y with
  | zero => exact congrArg _ (show x = y from h)
  | succ n ih =>
    rcases h with h | ⟨z,h,e⟩
    · exact ih h
    exact (ih h).trans (G.adj_component e)

/-- Every walk ending near a fixed finite set starts in a finite set. -/
theorem local_finite (n : ℕ) (T : Finset V) :
    ∃ S : Finset V, ∀ x y, y ∈ T → Reach G.adj n x y → x ∈ S := by
  induction n generalizing T with
  | zero =>
    exact ⟨T,fun x y h r => (show x = y from r).symm ▸ h⟩
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih (T ∪ (T.biUnion G.out).image G.dst)
    refine ⟨S,fun x y hy p => ?_⟩
    rcases p with h | ⟨z,h,e⟩
    · exact hS x y (mem_union_left _ hy) h
    obtain ⟨d,hd,he⟩ := G.adj_symm _ _ e
    exact hS x z (mem_union_right _ (mem_image.mpr
      ⟨d,mem_biUnion.mpr ⟨y,hy,(G.mem _ _).mpr hd⟩,he⟩)) h

theorem free_adj {x y : V} (h : G.free C P f x y) : G.adj x y := by
  obtain ⟨_,_,e,a,b,_⟩ := h
  exact ⟨e,a,b⟩

theorem first_exit {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∉ U)
    (h : Reach (G.free C P f) p x y) :
    ∃ v ∈ U, Reach G.adj p x v ∧ ∃ w ∉ U, G.free C P f v w := by
  induction p generalizing y with
  | zero => exact (hy ((show x = y from h) ▸ hx)).elim
  | succ n ih =>
    have more (z) (hz : z ∉ U) (h : Reach (G.free C P f) n x z) :
        ∃ v ∈ U, Reach G.adj (n+1) x v ∧ ∃ w ∉ U, G.free C P f v w := by
      obtain ⟨v,hv,d,e⟩ := ih hz h
      exact ⟨v,hv,.inl d,e⟩
    rcases h with h | ⟨z,h,e⟩
    · exact more _ hy h
    by_cases hz : z ∈ U
    · exact ⟨z,hz,.inl (h.map (fun _ _ => G.free_adj C P f)),y,hy,e⟩
    exact more _ hz h

/-- One end in every component, stated by the crossing-edge condition. -/
def oneEnd : Prop :=
  ∀ v U, U ⊆ G.exterior ∅ v → U.Infinite → (G.exterior ∅ v \ U).Infinite →
    ∀ T : Finset V, ∃ x ∈ U, x ∉ T ∧ ∃ y ∉ U, G.adj x y

/-- (21). Every original edge maps to a walk of at most p free steps.
Pull an infinite partition back by the retraction and find a crossing far
enough away to avoid any prescribed finite set of initial vertices. -/
theorem equation21 (small : G.small P m) (esc : G.escapes) (one : G.oneEnd)
    (hs : G.short C P f m p) :
    G.crosses C P f ∧ ∀ t, ∀ v ∉ P, ∀ w ∉ P,
      Reach G.adj t v w → Reach (G.free C P f) (p*t) v w := by
  obtain ⟨τ,out,fix,near,step⟩ := G.retract P m small esc
  have single (x y) (e : G.adj x y) := hs _ (out x) _ (out y) (step _ _ e)
  constructor
  · intro v U sub hi hj T
    let U' := {x | G.component x = G.component v ∧ τ x ∈ U}
    have a : U.Infinite := hi
    have b : U'.Infinite := a.mono fun x h => ⟨(sub h).1,by rw [fix x (sub h).2]; exact h⟩
    have c : (G.exterior ∅ v \ U').Infinite := by
      refine hj.mono ?_
      intro x h
      exact ⟨⟨h.1.1,Set.notMem_empty _⟩,fun e => h.2 ((fix x h.1.2) ▸ e.2)⟩
    obtain ⟨S,hS⟩ := G.local_finite (m+p) T
    obtain ⟨x,hx,hx',y,hy,e⟩ := one v U' (fun _ h => ⟨h.1,Set.notMem_empty _⟩) b c S
    have hn : τ y ∉ U := fun h => hy ⟨(G.adj_component e).symm.trans hx.1,h⟩
    obtain ⟨z,hz,r,d⟩ := G.first_exit C P f p hx.2 hn (single _ _ e)
    exact ⟨z,hz,fun h => hx' (hS x z h ((near x).add r)),d⟩
  · intro t v hv w hw h
    have go : ∀ n y, Reach G.adj n v y → Reach (G.free C P f) (p*n) (τ v) (τ y) := by
      intro n y h'
      induction n generalizing y with
      | zero => rw [show v = y from h']; exact Reach.refl _ _
      | succ n ih =>
        rw [Nat.mul_succ]
        rcases h' with h' | ⟨z,h',e⟩
        · exact (ih y h').mono (Nat.le_add_right _ _)
        exact (ih z h').add (single z y e)
    simpa only [fix v hv,fix w hw] using go t w h

end Paper6.Flow.Network
