import PolycyclicQuotients.FirstStep
import PolycyclicQuotients.Kernels
import SolvableProof.Induction

/-! # Return tests over a normal subgroup

Proposition 26, from the permanent comparisons of RayjunWang's proof (`Parallel.run`). -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise SolvableHyperfinite.Parallel
open SolvableHyperfinite (Sys BM)
open SolvableHyperfinite.Charts (Kernel)

variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul Γ X] (D : Sys Γ X)

/-- **Proposition 26.** Let `A` be a tractable normal subgroup such that all systems of records over
`Γ/A` are regular, and let the sets `T j` be invariant under conjugation by `A`. The space is the
union of a small set and countably many invariant Borel sets `V i`. On the part of `V i` in one
class of its home there is one bound for each `j`: if an element of `T j` returns, then some element
of `T j` returns at a cost within this bound. -/
theorem tests (A : Subgroup Γ) [A.Normal] (tract : Kernel A) (quot : AllRegular (Γ ⧸ A))
    (T : ℕ → Set Γ) (inv : ∀ j, ∀ a ∈ A, ∀ g ∈ T j, a*g*a⁻¹ ∈ T j) :
    ∃ (V : ℕ → X → Prop) (H : ℕ → D.Home), (∀ i, BM (V i)) ∧ (∀ i, D.Inv (V i)) ∧
      D.Small (fun x => ∀ i, ¬ V i x) ∧
      ∀ i j m x, ∃ b, ∀ y, (H i).row m x y → V i y →
        (∃ g ∈ T j, g ∈ D.K y) → ∃ g ∈ T j, D.J b y g y := by
  let π := QuotientGroup.mk' A
  have ker (a : Γ) (h : a ∈ π.ker) : a ∈ A := by rwa [QuotientGroup.ker_mk'] at h
  let _ : MeasurableSpace (Γ ⧸ A) := ⊤
  have : DiscreteMeasurableSpace (Γ ⧸ A) := ⟨fun _ => trivial⟩
  have : Countable (Γ ⧸ A) := (QuotientGroup.mk'_surjective A).countable
  have : Kernel π.ker := by
    rw [show π.ker = A from QuotientGroup.ker_mk' A]
    exact tract
  obtain ⟨Q⟩ := SolvableHyperfinite.Parallel.configure D (QuotientGroup.mk'_surjective A)
  obtain ⟨R⟩ := SolvableHyperfinite.Parallel.run Q
  let T' (j : ℕ) : SolvableHyperfinite.Parallel.Target π :=
    ⟨T j,fun a g ha hg => inv j a (ker a ha) g hg⟩
  choose H hH using fun a : Bool × ℕ => R.quick_home T' a.1 a.2 (quot _ (R.data T' a.1 a.2))
  obtain ⟨n,hn⟩ := exists_surjective_nat (Bool × ℕ)
  refine ⟨fun i => R.Good T' (n i).1 (n i).2,fun i => H (n i),fun i => R.live_bm _ _,
    fun i => R.live_inv _ _,R.rare.sub fun x hx rich => ?_,fun i j m x => hH (n i) j m x⟩
  obtain ⟨i,k,l⟩ := R.live_cover (R.tests T') rich
  obtain ⟨a,ha⟩ := hn (i,k)
  refine hx a ?_
  change R.Good T' (n a).1 (n a).2 x
  rw [ha]
  exact l

end PolycyclicQuotients
