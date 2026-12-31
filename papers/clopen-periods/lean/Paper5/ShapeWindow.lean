import Paper5.ShapeField

/-! # Locality of the first three marking rules (§14.4)

Before choosing the last covering radius, check all the other marking
rules on finite windows. A translated repair satisfies these tests.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G) (F : ℕ → Space S k H)
  (n : ℕ) (P : Set (Mark G)) (u : G → SiteData G)

structure Partial : Prop extends Scattered D J P (n+1), Draws J F P u where
  cover : ∀ i < n, ∀ v, ∃ g ∈ descendants J P i, D.d v g ≤ (J i).R

def translated (g : G) (P : Set (Mark G)) : Set (Mark G) :=
  {p | (g⁻¹*p.1,p.2) ∈ P}

variable {D J F n P u} {C l : ℝ}

theorem Partial.shifted (h : Partial D J F n P u) (g : G) :
    Partial D J F n (translated g P) (shift g u) := by
  have mv (x : G) (p : Mark G) :
      x ∈ hole J p.1 p.2 ↔ g⁻¹*x ∈ hole J (g⁻¹*p.1) p.2 := by
    simp [hole,mem_copy,mul_assoc]
  refine ⟨⟨fun p hp => h.bounds (g⁻¹*p.1,p.2) hp,?_⟩,
    ⟨?_,h.solves.shifted g,?_⟩,?_⟩
  · intro p hp q hq ne x hx y hy
    have e : (g⁻¹*p.1,p.2) ≠ (g⁻¹*q.1,q.2) := by
      intro eq
      exact ne (Prod.ext (mul_left_cancel (Prod.mk.inj eq).1) (Prod.mk.inj eq).2)
    rw [← D.left g⁻¹]
    exact h.far _ hp _ hq e _ ((mv x p).mp hx) _ ((mv y q).mp hy)
  · ext x
    change g⁻¹*x ∈ reserved u ↔ _
    rw [h.region_eq]
    constructor
    · rintro ⟨⟨a,i⟩,ha,hx⟩
      exact ⟨(g*a,i),show (g⁻¹*(g*a),i) ∈ P by simpa,(mv _ _).mpr (by simpa)⟩
    · rintro ⟨p,hp,hx⟩
      exact ⟨(g⁻¹*p.1,p.2),hp,(mv x p).mp hx⟩
  · intro p hp v hv s hs
    change flow u (g⁻¹*(p.1*v)) s = _
    rw [← mul_assoc]
    exact h.copies (g⁻¹*p.1,p.2) hp v hv s hs
  · intro i hi v
    obtain ⟨x,⟨⟨a,r⟩,ha,he⟩,d⟩ := h.cover _ hi (g⁻¹*v)
    refine ⟨g*x,⟨(g*a,r),show (g⁻¹*(g*a),r) ∈ P by simpa,?_⟩,
      by simpa using (D.left g (g⁻¹*v) x).trans_le d⟩
    rcases branch_mem.mp he with ⟨rfl,rfl⟩|⟨w,hw,rfl⟩
    · exact mem_insert_self _ _
    exact branch_mem.mpr (.inr ⟨w,hw,mul_assoc _ _ _⟩)

theorem partial_of_local (hr : Ready D J C l (n+1)) (sol : Solves S H k u)
    (test : ∀ x, ∃ Q w, Partial D J F n Q w ∧
      (∀ p : Mark G, D.d x p.1 ≤ 3*span J (n+1) → (p ∈ P ↔ p ∈ Q)) ∧
      ∀ y, D.d x y ≤ 3*span J (n+1) → u y = w y) :
    Partial D J F n P u := by
  have atx (x : G) : D.d x x ≤ 3*span J (n+1) := by rw [D.self]; omega
  have bounds (p) (hp : p ∈ P) : p.2 < n+1 := by
    obtain ⟨Q,w,h,e,_⟩ := test p.1
    exact h.bounds _ ((e p (atx _)).mp hp)
  refine ⟨⟨bounds,?_⟩,⟨?_,sol,?_⟩,?_⟩
  · intro p hp q hq ne
    obtain ⟨Q,w,h,e,_⟩ := test p.1
    by_contra f
    exact f (h.far p ((e p (atx _)).mp hp) q ((e q
      (conflict hr (bounds _ hp) (bounds _ hq) f)).mp hq) ne)
  · ext x
    obtain ⟨Q,w,h,e,d⟩ := test x
    have eq : x ∈ reserved u ↔ x ∈ reserved w := by
      change (u x).1 = true ↔ (w x).1 = true
      rw [d _ (atx _)]
    rw [eq,h.region_eq]
    constructor
    · rintro ⟨p,hp,hx⟩
      have := near_hole hr (h.bounds _ hp) hx
      exact ⟨p,(e p (by rw [D.symm]; omega)).mpr hp,hx⟩
    · rintro ⟨p,hp,hx⟩
      have := near_hole hr (bounds _ hp) hx
      exact ⟨p,(e p (by rw [D.symm]; omega)).mp hp,hx⟩
  · intro p hp v hv s hs
    obtain ⟨Q,w,h,e,d⟩ := test p.1
    have := near_hole hr (bounds _ hp) ((mem_hole J p.1 p.2 _).mpr ⟨v,hv,rfl⟩)
    rw [flow,d (p.1*v) (by omega)]
    exact h.copies _ ((e p (atx _)).mp hp) v hv s hs
  · intro i hi x
    obtain ⟨Q,w,h,e,_⟩ := test x
    obtain ⟨v,⟨p,hp,he⟩,d⟩ := h.cover _ hi x
    have := near_desc hr (h.bounds _ hp) he
    have := span_le (n := n+1) J (Nat.lt_succ_of_lt hi)
    have t := D.triangle x v p.1
    rw [D.symm v p.1] at t
    exact ⟨v,⟨p,(e p (by omega)).mpr hp,he⟩,d⟩

end Paper5.Reduction.Shapes
