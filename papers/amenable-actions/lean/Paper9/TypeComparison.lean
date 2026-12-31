import Paper9.TypeCharts

/-! §2.1. The quotient order and equality tests on common representatives.
Positive target row count permits total instructions off the source. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut.Types
variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B D E : Stack C}

variable {I : Type} [Finite I] {P : Set (X × I) → Prop}
    {U V : Set (X × I)} {u : ∀ i, C {x | (x,i) ∈ U}} {v : ∀ i, C {x | (x,i) ∈ V}}
    {m n : ℕ}


/-- The packing test on two representatives for the algebraic inequality. -/
theorem packs_iff (law : Law G C) (ps : Law (G × Equiv.Perm I) P)
    (s : Slices C P) (pos : 0 < n) :
    m • ofSet law U u ≤ n • ofSet law V v ↔ Packs (G × Equiv.Perm I) P U V m n := by
  unfold ofSet
  rw [mk_rows,mk_rows,mk_le]
  constructor
  · rintro ⟨f,inj,⟨r⟩⟩
    obtain ⟨p,_⟩ := to_chart ps s pos inj r
    exact ⟨p⟩
  rintro ⟨p⟩
  obtain ⟨f,inj,r,_⟩ := from_chart law s p u v
  exact ⟨f,inj,r⟩

/-- A single target row is filled exactly when the map of stacks is onto. -/
theorem Realizes.onto {f : ((stack U u).rows 1).Pt → ((stack V v).rows 1).Pt}
    {p : Chart (G × Equiv.Perm I) P U V (Fin 1) (Fin 1)} (h : Realizes f p) :
    Function.Surjective f ↔ ∀ y ∈ V, ∃ x ∈ U, (p.step 0 x).1 • x = y := by
  constructor
  · intro a y hy
    obtain ⟨⟨⟨x,i,t⟩,hx⟩,e⟩ := a (put v 0 y hy)
    have t0 : (t : Fin 1) = 0 := Subsingleton.elim _ _
    subst t
    refine ⟨(x,i),hx,?_⟩
    have eq := h 0 (x,i) hx
    rw [show f (put u 0 (x,i) hx) = _ from e] at eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq.symm
    exact Prod.ext a (Prod.mk.inj b).1
  rintro a ⟨⟨y,j,t⟩,hy⟩
  obtain ⟨x,hx,e⟩ := a (y,j) hy
  refine ⟨put u 0 x hx,Subtype.ext ?_⟩
  rw [h 0 x hx,e]
  exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

/-- Equality means a packing onto the target, even for empty stacks. -/
theorem eq_iff (law : Law G C) (ps : Law (G × Equiv.Perm I) P) (s : Slices C P) :
    ofSet law U u = ofSet law V v ↔
      ∃ p : Chart (G × Equiv.Perm I) P U V (Fin 1) (Fin 1),
      ∀ y ∈ V, ∃ x ∈ U, (p.step 0 x).1 • x = y := by
  unfold ofSet
  rw [← one_smul ℕ (mk law (stack U u)),← one_smul ℕ (mk law (stack V v)),
    mk_rows,mk_rows,mk_eq]
  constructor
  · rintro ⟨f,⟨r⟩⟩
    obtain ⟨p,h⟩ := to_chart ps s (by decide : 0 < 1) f.injective r
    exact ⟨p,h.onto.mp f.surjective⟩
  rintro ⟨p,k⟩
  obtain ⟨f,inj,r,h⟩ := from_chart law s p u v
  exact ⟨Equiv.ofBijective f ⟨inj,h.onto.mpr k⟩,r⟩

end Paper9.Cut.Types
