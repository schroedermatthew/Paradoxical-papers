import Paper9.EmbedRow

/-! Enlarge rows by a finite set of moves. If all lifts of a point
into the original row are linked there, the pulled-back relation
is a partial equivalence relation on the enlarged active set. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G] {D : Subgroup G}

def Within (F : Finset G) (D : Subgroup G) : Prop := ∀ g ∈ F, g ∈ D
variable {F L : Finset G}

theorem Within.inv (h : Within F D) : Within F⁻¹ D := by
  intro g hg
  obtain ⟨v,hv,rfl⟩ := mem_inv.mp hg
  exact D.inv_mem (h _ hv)

theorem Within.mul (h : Within F D) (k : Within L D) : Within (F*L) D := by
  intro g hg
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hg
  exact D.mul_mem (h _ hu) (k _ hv)

structure Bag (G : Type) [Group G] (D : Subgroup G) where
  A : Finset G
  sub : Within A D
  one : 1 ∈ A
  inv : ∀ g ∈ A, g⁻¹ ∈ A

namespace Bag
variable (a : Bag G D)

def ball : ℕ → Finset G
  | 0 => {1}
  | n+1 => ball n * a.A

theorem mono : Monotone a.ball := by
  apply monotone_nat_of_le_succ
  intro n g hg
  rw [ball]
  exact mem_mul.mpr ⟨_,hg,_,a.one,mul_one _⟩

theorem one_ball (n : ℕ) : 1 ∈ a.ball n := a.mono (Nat.zero_le n) (mem_singleton_self _)

theorem ball_sub (n : ℕ) : Within (a.ball n) D := by
  induction n with
  | zero =>
    intro g hg
    rw [mem_singleton.mp hg]
    exact D.one_mem
  | succ n ih => rw [ball]; exact ih.mul a.sub

end Bag

namespace Row
variable [TopologicalSpace X] [MulAction G X] (r : Row G X D)
  (a : Bag G D) (P : Finset G)

def near (x : X) : Prop := ∃ u ∈ P, r.active (u • x)

theorem near_lc [ContinuousConstSMul G X] : LC (r.near P) :=
  lc_exists P fun g _ => r.lc.comp (continuous_const_smul g)

theorem farther {n : ℕ} {x : X} (h : r.near (a.ball n) x)
    {g : G} (hg : g ∈ a.A) : r.near (a.ball (n+1)) (g • x) := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u*g⁻¹,mem_mul.mpr ⟨_,hu,_,a.inv g hg,rfl⟩,by rw [mul_smul,inv_smul_smul]; exact e⟩

theorem nearer {i j : ℕ} {x : X} (le : i ≤ j) (h : r.near (a.ball i) x) :
    r.near (a.ball j) x := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨_,a.mono le hu,e⟩

def lifted (x y : X) : Prop := ∃ u ∈ P, ∃ v ∈ P, r.E (u • x) (v • y)

theorem centers (h : r.links (P*a.A*P⁻¹)) {x : X} {u v g : G} (hu : u ∈ P)
    (hv : v ∈ P) (hg : g ∈ a.A) (hx : r.active (u • x)) (hy : r.active (v • g • x)) :
    r.E (u • x) (v • g • x) := by
  have e : (v*g*u⁻¹) • u • x = v • g • x := by rw [mul_smul,inv_smul_smul,mul_smul]
  rw [← e] at hy ⊢
  exact h _ (mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,hv,_,hg,rfl⟩,_,
    mem_inv.mpr ⟨_,hu,rfl⟩,rfl⟩) _ hx hy

def thicken [ContinuousConstSMul G X] (sub : Within P D) (h : r.links (P*a.A*P⁻¹)) :
    Row G X D where
  E := r.lifted P
  sym := by
    rintro x y ⟨u,hu,v,hv,e⟩
    exact ⟨_,hv,_,hu,r.sym e⟩
  trans := by
    rintro x y z ⟨u,hu,v,hv,e⟩ ⟨w,hw,t,ht,f⟩
    have eq := r.centers a P h hv hw a.one (r.right e) (by rw [one_smul]; exact r.left f)
    rw [one_smul] at eq
    exact ⟨_,hu,_,ht,r.trans e (r.trans eq f)⟩
  M := P⁻¹*r.M*P
  sub := (sub.inv.mul r.sub).mul sub
  bound := by
    rintro x y ⟨u,hu,v,hv,e⟩
    obtain ⟨g,hg,eg⟩ := r.bound _ _ e
    exact ⟨v⁻¹*g*u,mem_mul.mpr ⟨_,mem_mul.mpr ⟨_,mem_inv.mpr ⟨_,hv,rfl⟩,_,hg,rfl⟩,
      _,hu,rfl⟩,by rw [mul_smul,mul_smul,eg,inv_smul_smul]⟩
  edge := by
    intro g hg
    unfold lifted
    refine lc_exists P fun u hu => lc_exists P fun v hv => ?_
    have d := D.mul_mem (D.mul_mem (sub _ hv) hg) (D.inv_mem (sub _ hu))
    have e := (r.edge _ d).comp (continuous_const_smul u)
    simp only [mul_smul,inv_smul_smul] at e
    exact e

theorem thick_links [ContinuousConstSMul G X] (sub : Within P D) (h : r.links (P*a.A*P⁻¹)) :
    (r.thicken a P sub h).links a.A := by
  rintro g hg x ⟨u,hu,_,_,e⟩ ⟨v,hv,_,_,f⟩
  exact ⟨_,hu,_,hv,r.centers a P h hu hv hg (r.left e) (r.left f)⟩

end Row
end Paper9.Embed
