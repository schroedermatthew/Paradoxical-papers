import Paper6.LayerSum
import Paper6.Transfer
import Paper5.ForestRelations

/-! # The forest test in Case II (§§10.1–10.4)
The selected forest is supplied as a Paper 5 family. An edge in the
initial block advances the layer and preserves the component coefficient. -/

namespace Paper6.Ray
open Paper5 Paper5.Grove
variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {m h : ℕ} {K : C → ℕ} [∀ c, NeZero (K c)]
  (φ : FreeGroup (Fin m) →* Γ) (G : Family Γ X (Layers K))

def Selected (I : C → C(X,ℤ)) (h : ℕ) : Prop :=
  ∀ c x, I c x = 1 → ∀ i : ZMod (K c), ∃ s : Finset (Fin m), m-h ≤ s.card ∧
    ∀ j ∈ s, G.edge x ⟨1,⟨c,i⟩⟩ ⟨φ (FreeGroup.of j),⟨c,i+1⟩⟩

omit [∀ c, NeZero (K c)] in
/-- (25). An eligible retained edge propagates activity and gives precisely
the inverse translate in the next layer. -/
theorem equation25 (I : C → C(X,ℤ))
    (act : ∀ c x i, G.active x ⟨1,⟨c,i⟩⟩ ↔ I c x = 1)
    (selected : Selected φ G I h)
    (A : V Γ (Layers K) → C(X,ℤ))
    (eqv : ∀ g : Γ, ∀ x v, A (g • v) (g • x) = A v x)
    (const : ∀ x v w, G.Linked x v w → A w x = A v x) (c : C) (x : X) :
    Many φ (I c) (fun i : ZMod (K c) => A ⟨1,⟨c,i⟩⟩) h x := by
  intro hx i
  obtain ⟨s,hs,e⟩ := selected c x hx i
  refine ⟨s,hs,fun j hj => ?_⟩
  let g := φ (FreeGroup.of j)
  let w : V Γ (Layers K) := ⟨g,⟨c,i+1⟩⟩
  have edge : G.edge x ⟨1,⟨c,i⟩⟩ w := e j hj
  have root : g⁻¹ • w = (⟨1,⟨c,i+1⟩⟩ : V Γ (Layers K)) := by
    change (⟨g⁻¹ * g,⟨c,i+1⟩⟩ : V Γ (Layers K)) = _
    rw [inv_mul_cancel]
  have yes := (G.active_eqv g⁻¹ x w).mpr (G.adj_active (Or.inr edge))
  have same := eqv g⁻¹ x w
  rw [root] at yes same
  exact ⟨(act _ _ _).mp yes, same.trans (const x _ w (.edge .self (Or.inl edge)))⟩

variable {W T : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
  [TotallyDisconnectedSpace W] [MulAction Γ W] [ContinuousConstSMul Γ W]
  [TopologicalSpace T] [MulAction Γ T] [ContinuousConstSMul Γ T]
  {B : SubMulAction Γ W} [CompactSpace B] [Fintype C]

/-- (19) in Case II, given the selected forest of §10.2, the filling map and the
partial divergence equations. The only input about ends is Paper 5, Lemma 7. -/
theorem forest_test (S : ℕ → SubMulAction Γ W)
    (cl : ∀ n, IsClosed (S n : Set W)) (dec : ∀ n, (S (n+1) : Set W) ⊆ S n)
    (lim : (B : Set W) = ⋂ n, (S n : Set W))
    (change : ∀ n, Base.FiniteChanges Γ (S n))
    (inf : period Γ B = 0) (free : ∀ (g : Γ) (x : B), g • x = x → g = 1)
    (hm : m = 2*h+5) (inj : Function.Injective φ)
    {J : Rows} (rows : ∀ c, ∃ k ∈ J, k.val = K c)
    (H : Family Γ B (Layers K)) (I : C → C(B,ℤ)) (p : C → ℤ)
    (act : ∀ c x i, H.active x ⟨1,⟨c,i⟩⟩ ↔ I c x = 1)
    (selected : Selected φ H I h)
    (background : ∀ c, (∑ i, H.rank ⟨1,⟨c,i⟩⟩) -
      ((K c : ℤ) * p c) • 1 ∈ differences Γ B)
    (fill : C(H.Whole,T)) (eqv : ∀ (g : Γ) x, fill (g • x) = g • fill x)
    (z : ℤ) (hz : z • (1 : C(T,ℤ)) ∈ differences Γ T) : (rowGcd J : ℤ) ∣ z := by
  have he : ((z • (1 : C(B,ℤ))).comp H.stopProj).comp H.includeWhole =
      (z • (1 : C(T,ℤ))).comp fill := by ext; simp
  obtain ⟨A,shift,_,same,rel⟩ := lemma7 H (fun g x _ => free g x) (z • 1)
    (he.symm ▸ differences_pullback fill eqv hz)
  choose a ha using fun c => constant_on_base φ S cl dec lim change hm inj (I c)
    (fun i : ZMod (K c) => A ⟨1,⟨c,i⟩⟩) (equation25 φ H I act selected A shift same c)
  apply layer_divides K rows p a
  refine layer_sum K inf (fun l => H.rank ⟨1,l⟩) (fun l => A ⟨1,l⟩) p a z rel
    (fun c i x ne => ha c x ((act c x i).mp ?_) i) background
  by_contra off
  exact ne (by simp [Family.rank_apply, Family.r, off])

end Paper6.Ray
