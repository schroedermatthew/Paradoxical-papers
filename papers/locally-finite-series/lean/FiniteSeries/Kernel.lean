import FiniteSeries.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group

/-! # §3.2. Finite subgroups absorbing conjugated short kernel elements -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable {Q : Type} [Group Q]
namespace Balls
variable (D : Balls G) (π : G →* Q)

/-- Membership in the current subgroup of the exhaustion. -/
def inside (g : G) := ∃ n, g ∈ D.B n

def Inner (H : Subgroup G) := ∀ g ∈ H, D.inside g

/-- Local finiteness restricted to the current subgroup and the kernel. -/
def Local := ∀ S : Set G, S.Finite → S ⊆ π.ker → (∀ g ∈ S, D.inside g) →
    (↑(Subgroup.closure S) : Set G).Finite

theorem inner_closure {S : Set G} (h : ∀ g ∈ S, D.inside g) :
    D.Inner (Subgroup.closure S) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x e => exact h x e
  | one => exact ⟨0,D.one _⟩
  | mul x y _ _ a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    exact ⟨_,D.mul hi hj⟩
  | inv x _ a =>
    obtain ⟨i,hi⟩ := a
    exact ⟨_,D.inv hi⟩

/-- Last use of Lemma 3. The color count is fixed before K. -/
def Uniform (X : Type) [MulAction G X] [MeasurableSpace X] :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ K : Subgroup G, (↑K : Set G).Finite → D.Inner K → K ≤ π.ker →
    ∃ (c : X → ℕ) (H : Subgroup G), (∀ i, Measurable fun x => c x = i) ∧
      (∀ x, c x < C) ∧ (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧
      (↑H : Set G).Finite ∧ D.Inner H ∧ H ≤ π.ker ∧
      ∀ t ∈ D.B k, ∀ x, c (t • x) = c x → ∃ h ∈ H, h • x = t • x

def errors (k n : ℕ) :=
  {g | ∃ w ∈ D.B (n*k), ∃ a ∈ D.B (5*k), π a = 1 ∧ g = w*a*w⁻¹}

def K (k n : ℕ) : Subgroup G := Subgroup.closure (D.errors π k n)

theorem normal (k n : ℕ) : D.K π k n ≤ π.ker := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,_,a,_,h,rfl⟩
  simp [MonoidHom.mem_ker,h]

theorem errors_inner (k n : ℕ) : ∀ g ∈ D.errors π k n, D.inside g := by
  rintro _ ⟨w,hw,a,ha,_,rfl⟩
  exact ⟨_,D.mul (D.mul hw ha) (D.inv hw)⟩

theorem finite_K (loc : D.Local π) (k n : ℕ) : (↑(D.K π k n) : Set G).Finite := by
  apply loc _ _ ((Subgroup.closure_le _).mp (D.normal π k n)) (D.errors_inner π k n)
  apply ((D.B (n*k+5*k+n*k)).finite_toSet).subset
  rintro _ ⟨w,hw,a,ha,_,rfl⟩
  exact D.mul (D.mul hw ha) (D.inv hw)

theorem mono_K (k : ℕ) : Monotone (D.K π k) := by
  intro n m e
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,a,ha,h,rfl⟩
  exact Subgroup.subset_closure ⟨w,D.mono (Nat.mul_le_mul_right k e) hw,a,ha,h,rfl⟩

theorem short_K (k n : ℕ) {a : G} (ha : a ∈ D.B (5*k)) (h : π a = 1) : a ∈ D.K π k n :=
  Subgroup.subset_closure ⟨1,D.one _,a,ha,h,by simp⟩

theorem conjugate_K (k n : ℕ) {t : G} (ht : t ∈ D.B k) {a : G}
    (h : a ∈ D.K π k n) : t*a*t⁻¹ ∈ D.K π k (n+1) := by
  induction h using Subgroup.closure_induction with
  | mem x e =>
    obtain ⟨w,hw,u,hu,h,rfl⟩ := e
    apply Subgroup.subset_closure
    refine ⟨t*w,?_,u,hu,h,by group⟩
    rw [Nat.add_mul,one_mul,Nat.add_comm]
    exact D.mul ht hw
  | one => simp
  | mul x y _ _ a b =>
    rw [show t*(x*y)*t⁻¹ = t*x*t⁻¹*(t*y*t⁻¹) by group]
    exact (D.K _ _ _).mul_mem a b
  | inv x _ a =>
    rw [show t*x⁻¹*t⁻¹ = (t*x*t⁻¹)⁻¹ by group]
    exact (D.K _ _ _).inv_mem a

theorem enlarge (loc : D.Local π) {H K : Subgroup G} (h : (↑H : Set G).Finite)
    (ih : D.Inner H) (sh : H ≤ π.ker) (k : (↑K : Set G).Finite)
    (ik : D.Inner K) (sk : K ≤ π.ker) :
    ∃ J : Subgroup G, (↑J : Set G).Finite ∧ D.Inner J ∧ H ≤ J ∧ K ≤ J ∧ J ≤ π.ker := by
  let S := (↑H : Set G) ∪ ↑K
  have sub : S ⊆ π.ker := union_subset sh sk
  have inn : ∀ g ∈ S, D.inside g := fun x e => e.elim (ih x) (ik x)
  exact ⟨_,loc S (h.union k) sub inn,D.inner_closure inn,
    fun _ e => Subgroup.subset_closure (.inl e),fun _ e => Subgroup.subset_closure (.inr e),
    (Subgroup.closure_le _).mpr sub⟩

end Balls
end FiniteSeries
