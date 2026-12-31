import Paper5.ShapeOuter
import Paper5.ShapeLists

/-! # Spacing a new outer mark (§13.2 and (37) of §14.3) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J : ℕ → Shape G} {M : ℕ → Set G} {n i j : ℕ} {C l : ℝ}

/-- For an existing outer mark of larger or equal scale j, a new
scale-i center outside the Rᵢ-balls has a hole outside the Lᵢ-buffer.
The lower-scale conflict rule in §14.3 takes care of j < i. -/
theorem spacing (hr : Ready D J C l n)
    (cov : Covered D J j (J j).B (J j).inner)
    (hij : i ≤ j) (hj : j < n) {u v : G}
    (uncovered : ∀ g, (g,i) ∈ branch J j u → (J i).R < D.d v g) :
    ∀ x ∈ hole J v i, ∀ y ∈ hole J u j, (J i).L < D.d x y := by
  intro x hx y hy
  by_contra! h
  have hi := hij.trans_lt hj
  have near : D.d v y ≤ T (J i) := by
    have := D.triangle v x y
    have := hr.radius_hole hi hx
    unfold T
    omega
  rcases lt_or_eq_of_le hij with lt|rfl
  · obtain ⟨z,hz,rfl⟩ := (mem_hole J _ _ _).mp hy
    obtain ⟨w,hw,he⟩ := cov i lt (u⁻¹*v) z hz
      (by rw [← D.left u,mul_inv_cancel_left]; exact near)
    have hgt := uncovered (u*w) (branch_mem.mpr (.inr ⟨w,hw,rfl⟩))
    have eq : D.d v (u*w) = D.d (u⁻¹*v) w := by simpa using D.left u (u⁻¹*v) w
    rw [eq] at hgt
    omega
  · have e := hr.radius_hole hi hy
    have hu := uncovered u (mem_insert_self _ _)
    have hv := D.triangle v y u
    rw [D.symm y u] at hv
    have := hr.radius _ hi
    omega

/-- The scale of a descendant is bounded by the outer scale and its
entire hole lies in the corresponding outer hole. -/
theorem branch_sub (hr : Ready D J C l n) {g h : G} (hj : j < n)
    (e : (g,i) ∈ branch J j h) : i ≤ j ∧ hole J g i ⊆ hole J h j := by
  rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨u,hu,rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨le,sub,_⟩ := hr.inner j hj _ _ hu
    exact ⟨le.le,copy_subset J sub⟩

/-- Separation of outer holes implies separation of all pairs of
descendants lying in distinct outer holes. -/
theorem branch_far (hr : Ready D J C l n) {a b g h : G} {r s : ℕ}
    (hr' : r < n) (hs : s < n)
    (far : ∀ x ∈ hole J a r, ∀ y ∈ hole J b s, (J (min r s)).L < D.d x y)
    (ei : (g,i) ∈ branch J r a) (ej : (h,j) ∈ branch J s b) (hij : i ≤ j) :
    ∀ x ∈ hole J g i, ∀ y ∈ hole J h j, (J i).L < D.d x y := by
  obtain ⟨ir,si⟩ := branch_sub hr hr' ei
  obtain ⟨js,sj⟩ := branch_sub hr hs ej
  have le := hr.mono i (min r s) (le_min ir (hij.trans js)) ((min_le_left _ _).trans_lt hr')
  exact fun x hx y hy => le.trans_lt (far x (si hx) y (sj hy))

/-- Marks in the same list satisfy (M2) by the witness at its creation. -/
theorem branch_internal {r : ℕ} (hr : Ready D J C l (r+1)) (hm : Marked D J M r)
    (hw : ∀ u j, (u,j) ∈ (J r).inner → u ∈ M j)
    {a g h : G} (ei : (g,i) ∈ branch J r a) (ej : (h,j) ∈ branch J r a)
    (hij : i ≤ j) (ne : (g,i) ≠ (h,j)) (outside : (h⁻¹*g,i) ∉ (J j).inner) :
    ∀ x ∈ hole J g i, ∀ y ∈ hole J h j, (J i).L < D.d x y := by
  have hh := hr.inner r (Nat.lt_succ_self _)
  rcases branch_mem.mp ei with ⟨eg,eq⟩|⟨u,hu,rfl⟩
  · rcases branch_mem.mp ej with ⟨eh,eq'⟩|⟨v,hv,rfl⟩
    · exact (ne (by rw [eg,eh,eq,eq'])).elim
    · have := (hh _ _ hv).1
      omega
  rcases branch_mem.mp ej with ⟨rfl,rfl⟩|⟨v,hv,rfl⟩
  · exact (outside (by simpa)).elim
  intro x hx y hy
  obtain ⟨w,hwx,rfl⟩ := (mem_hole J _ _ _).mp hx
  obtain ⟨z,hwy,rfl⟩ := (mem_hole J _ _ _).mp hy
  rw [mul_assoc,mul_assoc,D.left]
  apply hm.far i j hij (hh _ _ hv).1 _ (hw _ _ hu) _ (hw _ _ hv)
  · exact fun e => ne (by rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2])
  · simpa [mul_assoc] using outside
  · exact (mem_hole J _ _ _).mpr ⟨_,hwx,rfl⟩
  · exact (mem_hole J _ _ _).mpr ⟨_,hwy,rfl⟩

end Paper5.Reduction.Shapes
