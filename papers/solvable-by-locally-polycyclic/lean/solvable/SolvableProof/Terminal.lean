-- Changed from the original in github.com/RayjunWang/Solvable, commit f77a9a1. See README.md.
import SolvableProof.RealAnswer

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Charts
open Sys Sys.Merge
variable [Countable Γ] [MeasurableEq X] {I : Type} {Q : Job D I}

variable {P R : I → Finset Γ} {c : I → ℕ}
  {q N : ℕ} {M : Set (Subgroup Γ × Subgroup Γ)} {x y : X} {g w v : Γ}

/-- The last stage. At `x` the charts serve a subgroup `K' x` of the return group of `x`. For each
finite set a tag bounds the returns of its elements that lie in this subgroup. -/
theorem terminal [Finite I] (hQ : ReadyFor (MonoidHom.id Γ) Q M) (K' : X → Subgroup Γ)
    (hK : ∀ x, Q.dom x → K' x ≤ D.K x ∧ (K' x,D.K x) ∈ M)
    (hH : ∀ (m : ℕ) (F : Finset Γ), ∃ t : H.Tag m, ∀ x, Q.dom x → ∀ g ∈ F, g ∈ K' x →
      D.Move (t x) x g x) : Plays H [] Q := by
  intro m C hC N
  obtain ⟨c,hc,h⟩ := hQ
  obtain ⟨P,hp,hP⟩ := request (hC.image (MonoidHom.id Γ)) Q
  obtain ⟨R,hr,⟨A⟩⟩ := h P hP
  obtain ⟨Z⟩ := scene A
  obtain ⟨t,ht⟩ := hH m Z.F
  letI := Fintype.ofFinite I
  let U := Finset.univ.biUnion (fun i => (R i)⁻¹ * R i)
  refine ⟨t,fun u => ⟨(U : Set Γ),U.finite_toSet,?_⟩⟩
  obtain ⟨W⟩ := transfer D 0 (N+u) Z.F
  refine Z.answer W (Q.refine H m C (U : Set Γ) t u) hc ?_ ?_ ?_ (Nat.le_add_right _ _)
  · exact fun i g hg => (hp i g).mpr ⟨g,hg,rfl⟩
  · intro i g hg
    refine ⟨?_,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩⟩
    obtain ⟨w,hw,v,hv,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp hw
    exact hr i v hv a ha _ rfl
  · intro x hx
    change Q.dom x ∧ t x = u at hx
    obtain ⟨le,hm⟩ := hK x hx.1
    exact ⟨K' x,le,fun g hg hk => (ht x hx.1 g hg hk).mono (by omega),hm⟩

end SolvableHyperfinite.Charts
