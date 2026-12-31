import Paper9.EmbedQuotient
import Paper9.EmbedProposition
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! §8.2. Pull the component rows through a finite normal
quotient, and apply the varying-dimension exhaustion theorem. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G Q X Y : Type} [Group G] [Group Q] [TopologicalSpace X] [MulAction G X]

theorem pull_rows [TopologicalSpace Y] [MulAction Q Y] {b : ℕ}
    (D : Subgroup G) (ρ : D →* Q) (sur : Function.Surjective ρ)
    (π : X → Y) (c : Continuous π) (equiv : ∀ g : D, ∀ x, π (g.val • x) = ρ g • π x)
    (K : Finset D) (fib : ∀ x y, π x = π y → ∃ k ∈ K, k.val • x = y)
    (h : DimRows Q Y ⊤ b) : DimRows G X D b := by
  intro A hA
  let a : ↥A → D := fun g => ⟨_,hA _ g.property⟩
  let B := A.attach.image fun g => ρ (a g)
  obtain ⟨r,hr,co⟩ := h B (fun _ _ => trivial)
  choose l hl using sur
  let R (i : Fin b) : Row G X D := {
    E x y := (r i).E (π x) (π y)
    sym := fun hx => (r i).sym hx
    trans := fun x y => (r i).trans x y
    M := (K * (r i).M.image l).image Subtype.val
    sub := by
      intro g hg
      obtain ⟨u,_,rfl⟩ := mem_image.mp hg
      exact u.property
    bound := by
      intro x y e
      obtain ⟨g,hg,eq⟩ := (r i).bound _ _ e
      obtain ⟨k,hk,ek⟩ := fib ((l g).val • x) y (by rw [equiv,hl,eq])
      exact ⟨(k*l g).val,mem_image_of_mem _ (mem_mul.mpr
        ⟨_,hk,_,mem_image_of_mem _ hg,rfl⟩),by rw [Subgroup.coe_mul,mul_smul,ek]⟩
    edge := by
      intro g hg
      have c' := ((r i).edge (ρ ⟨g,hg⟩) trivial).comp c
      simp only [← equiv] at c'
      exact c'
  }
  refine ⟨R,?_,fun x => co (π x)⟩
  intro i g hg x hx hy
  have m : ρ ⟨g,hA _ hg⟩ ∈ B := mem_image_of_mem _ (mem_attach A ⟨g,hg⟩)
  have e : π (g • x) = ρ ⟨g,hA _ hg⟩ • π x := equiv ⟨g,_⟩ x
  change (r i).active (π (g • x)) at hy
  change (r i).E (π x) (π (g • x))
  rw [e] at hy ⊢
  exact hr _ _ m _ hx hy

theorem zero_subspace [ZeroDimensionalSpace X] (V : Set X) : ZeroDimensionalSpace V := by
  apply ZeroDimensionalSpace.of_isTopologicalBasis _ (isTopologicalBasis_isClopen.induced
    (Subtype.val : V → X))
  rintro _ ⟨U,hu,rfl⟩
  exact (show IsClopen U from hu).preimage continuous_subtypeVal

variable [ContinuousConstSMul G X] [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]

theorem dim_finite_quotient (D : Subgroup G) (ρ : D →* Q) (sur : Function.Surjective ρ)
    [Finite ρ.ker] (fixed : ∀ g : D, ∀ x : X, g.val • x = x → ρ g = 1)
    (dim : FreeDimension Q) : ∃ b, DimRows G X D b := by
  let : ContinuousConstSMul D X := ⟨fun g => continuous_const_smul g.val⟩
  obtain ⟨V,p,e⟩ := finite_projection (digits X) ρ sur
  let : MulAction Q V := p.action
  have : ContinuousConstSMul Q V := p.continuous
  have free : Free Q V := by
    apply Free.of_fixed
    intro q y h
    obtain ⟨g,rfl⟩ := sur q
    have a : p.π (g • p.sec y) = p.π (p.sec y) := by
      rw [← p.op_proj,p.right]
      exact h
    obtain ⟨k,hk,ek⟩ := (e _ _).mp a
    have b := fixed (k*g) (p.sec y) (by rw [Subgroup.coe_mul,mul_smul]; exact ek)
    rwa [map_mul,MonoidHom.mem_ker.mp hk,one_mul] at b
  have : ZeroDimensionalSpace V := zero_subspace V
  obtain ⟨b,hb⟩ := dim V free
  refine ⟨b,pull_rows D ρ sur p.π p.cont (fun g x => (p.op_proj g x).symm)
    (Set.toFinite (ρ.ker : Set D)).toFinset ?_ (hb.rows free)⟩
  intro x y a
  obtain ⟨g,hg,eg⟩ := (e _ _).mp a
  exact ⟨g,by rw [Set.Finite.mem_toFinset]; exact hg,eg⟩

theorem proposition23 [Countable G] (D : ℕ → Subgroup G) (le : Monotone D)
    (ex : ∀ g, ∃ n, g ∈ D n)
    (N : ∀ n, Subgroup (D n)) [∀ n, (N n).Normal] [∀ n, Finite (N n)]
    (fixed : ∀ n, ∀ g : D n, ∀ x : X, g.val • x = x → g ∈ N n)
    (dim : ∀ n, FreeDimension (D n ⧸ N n)) : PropertyQ G X := by
  apply proposition23_rows D le ex
  intro n
  have : Finite (QuotientGroup.mk' (N n)).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  exact dim_finite_quotient (D n) (QuotientGroup.mk' (N n)) (QuotientGroup.mk'_surjective _)
    (fun g x h => (QuotientGroup.eq_one_iff _).mpr (fixed n g x h)) (dim n)

end Paper9.Embed
