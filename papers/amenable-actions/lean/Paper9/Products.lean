import Paper9.ProductsClopen

/-! §5.4. The eventual fixation index may depend on the point. Beyond it
all remaining factors act first and fix that point, so its class is finite. -/

namespace Paper9.ProductData
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (D : ProductData G X) {n k l : ℕ} {x : X}

/-- The image of the product stabilizes at x as soon as the remaining
stabilizer factors fix x. The products themselves can keep increasing. -/
theorem image_stable (hn : n ≤ k) (hx : ∀ j > k, ∀ s ∈ D.S j x, s • x = x) (hl : k ≤ l) :
    (fun a : G => a • x) '' D.A n l x = (fun a : G => a • x) '' D.A n k x := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    apply Set.Subset.antisymm _ (Set.image_mono (D.A_mono hn (Nat.le_succ_of_le hl) x))
    rintro _ ⟨a,ha,rfl⟩
    rw [D.A_step (hn.trans hl)] at ha
    obtain ⟨u,hu,s,hs,rfl⟩ := Set.mem_mul.mp ha
    rw [← ih]
    refine ⟨u,hu,?_⟩
    change u • x = (u*s) • x
    rw [mul_smul,hx _ (Nat.lt_succ_of_le hl) s hs]

theorem class_eq (hn : n ≤ k) (hx : ∀ j > k, ∀ s ∈ D.S j x, s • x = x) :
    {y | D.R n x y} = (fun a : G => a • x) '' D.A n k x := by
  ext y
  constructor
  · rintro ⟨l,hl,a,ha,he⟩
    rw [← D.image_stable hn hx (le_max_right l k)]
    exact ⟨a, D.A_mono hl (le_max_left _ _) x ha, he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨k,hn,a,ha,he⟩

variable (hfix : ∀ x : X, ∃ j, ∀ k ≥ j, ∀ g ∈ D.S k x, g • x = x)

include hfix

theorem R_finite (n : ℕ) (x : X) : {y | D.R n x y}.Finite := by
  obtain ⟨j,hj⟩ := hfix x
  have hn := le_max_left n j
  have hx (l) (hl : max n j < l) := hj l ((le_max_right _ _).trans hl.le)
  rw [D.class_eq hn hx]
  exact ((D.hfin _).subset (D.A_le hn x)).image _

theorem finiteClopen (n : ℕ) :
    FiniteClopen (fun g : G => fun x : X => g • x) (D.R n) where
  symm := fun ⦃_ _⦄ h => D.R_symm h
  trans := fun ⦃_ _ _⦄ h h' => D.R_trans h h'
  orbit := fun ⦃_ _⦄ h => D.R_orbit h
  finite := D.R_finite hfix n
  clopen := D.R_clopen n

/-- The ordered-product exhaustion, with full equivalence relations at
every stage and exactly the orbit relation as their increasing union. -/
theorem exhaustion :
    ∃ R : ℕ → X → X → Prop, (∀ n, Equivalence (R n)) ∧
      (∀ n, FiniteClopen (fun g : G => fun x : X => g • x) (R n)) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ ∃ g : G, g • x = y :=
  ⟨D.R,D.R_equiv,D.finiteClopen hfix,fun _ _ _ h => D.R_next h,D.R_union⟩

end Paper9.ProductData
