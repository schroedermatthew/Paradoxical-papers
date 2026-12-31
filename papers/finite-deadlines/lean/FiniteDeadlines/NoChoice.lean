import FiniteDeadlines.Coding
import FiniteDeadlines.Stages
import FiniteDeadlines.Shift

/-! # §5. No Borel set meets every orbit in a finite nonempty set -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


open Topology MulAction

def flip (i : ℕ) (u : ℕ → Bool) (j : ℕ) := if i = j then !(u j) else u j

theorem flip_self (i : ℕ) : Function.Involutive (flip i) := by
  intro u
  funext j
  by_cases h : i = j <;> simp [flip,h]

theorem flip_cont (i : ℕ) : Continuous (flip i) := by
  apply continuous_pi
  intro j
  by_cases e : i = j
  · simpa only [flip,ite_eq_left e,Function.comp_def] using
      (continuous_of_discreteTopology (f := Bool.not)).comp
        (continuous_apply (A := fun _ : ℕ => Bool) j)
  simpa only [flip,ite_eq_right e] using continuous_apply (A := fun _ : ℕ => Bool) j

def flipHomeo (i : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
  ⟨⟨flip i,flip i,flip_self i,flip_self i⟩,flip_cont i,flip_cont i⟩

theorem flip_inj (u : ℕ → Bool) : Function.Injective fun i => flip i u := by
  intro i j e
  by_contra n
  have h := congrFun e j
  cases a : u j <;> simp [flip,n,a] at h

/-- A nonmeagre Borel set contains infinitely many one-bit changes
of a single sequence. Only bits outside a fixed cylinder are changed. -/
theorem many_flips {A : Set (ℕ → Bool)} (b : MeasurableSet A) (big : ¬ IsMeagre A) :
    ∃ u : ℕ → Bool, ∃ D : Finset ℕ, ∀ i ∉ D, flip i u ∈ A := by
  obtain ⟨V,op,ne,come⟩ := open_patch b big
  have all : ∀ᶠ u in residual (ℕ → Bool), ∀ i, flip i u ∈ V → flip i u ∈ A :=
    eventually_countable_forall.mpr fun i =>
      (tendsto_residual_of_isOpenMap (flip_cont i) (flipHomeo i).isOpenMap).eventually come
  obtain ⟨u,hx,hu⟩ := (dense_of_mem_residual all).exists_mem_open op ne
  obtain ⟨D,hD⟩ := Binary.cylinder op hu
  refine ⟨u,D,fun i hi => hx i (hD _ ?_)⟩
  intro j hj
  exact ite_eq_right (show i ≠ j by rintro rfl; contradiction)

theorem no_finite (B : Plan) (S : Set B.X) (b : MeasurableSet S)
    (hits : ∀ x, ∃ g : Z, g • x ∈ S) :
    ¬ ∀ x, {y | y ∈ S ∧ orbitRel Z B.X y x}.Finite := by
  let : Countable Z := Countable.of_equiv ℤ Multiplicative.ofAdd
  intro finite
  let A := fun g : Z => {u | g • B.code u ∈ S}
  have big : ∃ g, ¬ IsMeagre (A g) := by
    by_contra! tiny
    have h : ∀ᶠ u in residual (ℕ → Bool), ∀ g, u ∉ A g :=
      eventually_countable_forall.mpr tiny
    obtain ⟨u,hu⟩ := (dense_of_mem_residual h).nonempty
    obtain ⟨g,hg⟩ := hits (B.code u)
    exact hu g hg
  obtain ⟨g,big⟩ := big
  have m : MeasurableSet (A g) := (measurable_const_smul g |>.comp B.m_code) b
  obtain ⟨u,D,f⟩ := many_flips m big
  let v := fun i => g • B.code (flip i u)
  have inj : Function.Injective v := fun _ _ e =>
    flip_inj u (B.code_inj ((MulAction.injective g) e))
  obtain ⟨i,out⟩ := (D.finite_toSet.union ((finite (B.code u)).preimage inj.injOn)).exists_notMem
  apply out
  refine Or.inr ⟨f i (fun a => out (Or.inl a)),?_⟩
  obtain ⟨h,eq⟩ := B.code_orbit u (flip i u) (i+1)
    (fun j hj => by simp [flip,show i ≠ j by omega])
  change h • B.code u = _ at eq
  exact ⟨g*h,by change (g*h) • B.code u = _; rw [mul_smul,eq]⟩

theorem no_selection (B : Plan) (S : Set B.X) (b : MeasurableSet S)
    (hits : ∀ x, ∃ g : Z, g • x ∈ S) :
    ¬ ∀ x, (cell B.unionR '' {y | y ∈ S ∧ orbitRel Z B.X y x}).Finite := by
  intro h
  apply B.no_finite S b hits
  intro x
  have fc : ∀ A ∈ cell B.unionR '' {y | y ∈ S ∧ orbitRel Z B.X y x}, Set.Finite A := by
    rintro _ ⟨y,_,rfl⟩
    exact finite_union y
  exact ((h x).sUnion fc).subset (fun y hy => Set.mem_sUnion.mpr
    ⟨cell B.unionR y,⟨y,hy,rfl⟩,B.unionR.refl y⟩)

end Plan
end FiniteDeadlines.Clockwork
