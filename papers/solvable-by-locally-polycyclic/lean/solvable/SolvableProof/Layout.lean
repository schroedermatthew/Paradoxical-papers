-- Changed from the original in github.com/RayjunWang/Solvable, commit f77a9a1. See README.md.
import SolvableProof.Kernel

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SolvableHyperfinite.Charts
open scoped Classical

open MetabelianHyperfinite LocalHirschHyperfinite.FiniteNeighborColoring
open scoped Pointwise IsMulCommutative
universe u v
variable {G J : Type u} {X : Type v} [Group G] [Group J] {p q d : ℕ}

open PaletteWord
variable {Γ : Type u} [Group Γ] {I : Type}
  {A : Subgroup G} {L : ProperIntegerLength G}
  {ρ : G →* J} {φ : Γ →* G} {r n m : ℕ}

open PaletteScale Packing
variable [Countable G] [Kernel ρ.ker] {B C : Finset J}

/-- Parameters fixed before the next finite test. The palette covers
every finite budget with the same number of colors. -/
structure Layout (ρ : G →* J) [Kernel ρ.ker] (L : ProperIntegerLength G)
    (B C : Finset J) (n : ℕ) where
  σ : Section ρ L
  p : ℕ
  r : ℕ
  m : ℕ
  room : n + 2*m + σ.top B ≤ r
  base : σ.top B ≤ m
  sites : ∀ w ∈ ball B (localRadius B.card p) * C, L.len (σ w) ≤ m
  fits : ∀ M : Finset G, (∀ a ∈ M, a ∈ band ρ.ker L r) → Colors ρ.ker (M * σ.middle B * M) p

theorem layout (hρ : Function.Surjective ρ) (L : ProperIntegerLength G)
    (B C : Finset J) (n : ℕ) : Nonempty (Layout ρ L B C n) := by
  obtain ⟨σ⟩ := Section.exists_of hρ L
  obtain ⟨p,r,hr,hc⟩ := Kernel.palette (A := ρ.ker) L (σ.middle B) (σ.midsymm B) B.card
    (n + 2 * (σ.top B + σ.top C) + σ.top B)
  let R := localRadius B.card p
  let m := σ.top B * R + σ.top B + σ.top C
  refine ⟨σ,p,r,m,?_,?_,?_,hc⟩
  · refine le_trans ?_ hr
    change n + 2*m + σ.top B ≤ (n + 2 * (σ.top B + σ.top C) + σ.top B) * (R+1)
    unfold m
    simp only [mul_add,add_mul,mul_one,mul_assoc]
    omega
  · unfold m
    omega
  · intro w hw
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp hw
    have h := σ.word ((mem_ball _ _ _).mp hb)
    exact (σ.mul _ _).trans (Nat.add_le_add (h.trans (Nat.le_add_right _ _)) (σ.le_top hc))

namespace Layout

variable (W : Layout ρ L B C n)

def U := ball B (localRadius B.card W.p) * C

def D := band ρ.ker L W.r

theorem mem_U {w : J} (hw : w ∈ C) : w ∈ W.U :=
  Finset.mem_mul.mpr ⟨1,(mem_ball _ _ _).mpr (word_one _ _),w,hw,one_mul _⟩

theorem step {g : G} {v w : J} (h : Span ρ.ker L n g) (hv : v ∈ W.U)
    (hw : w ∈ W.U) (hk : v * ρ g = w) : W.σ v * g * (W.σ w)⁻¹ ∈ W.D :=
  W.σ.step h hk (W.sites v hv) (W.sites w hw) ((Nat.le_add_right _ _).trans W.room)

theorem defect {s w : J} (hs : s ∈ B) (hw : w ∈ W.U) (ht : s*w ∈ W.U) :
    W.σ (s*w) * (W.σ w)⁻¹ * (W.σ s)⁻¹ ∈ W.D := by
  apply band_mem
  · simp [MonoidHom.mem_ker,W.σ.projects,mul_assoc]
  have a := W.sites _ hw
  have b := W.sites _ ht
  have c := W.σ.le_top hs
  have d := L.len_mul (W.σ (s*w)) (W.σ w)⁻¹
  have e := L.len_mul (W.σ (s*w) * (W.σ w)⁻¹) (W.σ s)⁻¹
  rw [L.len_inv] at d e
  have f := W.room
  omega

end Layout

end SolvableHyperfinite.Charts
