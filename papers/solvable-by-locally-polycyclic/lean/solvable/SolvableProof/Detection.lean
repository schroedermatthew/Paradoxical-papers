-- Changed from the original in github.com/RayjunWang/Solvable, commit f77a9a1. See README.md.
import SolvableProof.Layout

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

open PaletteBox Packing
variable [Countable G] [Kernel ρ.ker] {B C : Finset J}

def symmList (V : Finset G) := insert 1 (V ∪ V⁻¹)

theorem in_symmList {V : Finset G} {g : G} (h : g ∈ V) : g ∈ symmList V :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

theorem inv_symmList (V : Finset G) (s : G) (hs : s ∈ symmList V) : s⁻¹ ∈ symmList V := by
  rcases Finset.mem_insert.mp hs with rfl|h
  · simp [symmList]
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

namespace Layout

variable (W : Layout ρ L B C n) {V : Finset G}

def liftSites := W.U.image W.σ

theorem close_moves (hV : ∀ a ∈ V, a ∈ W.D) :
    ∃ M : Finset G, (∀ a ∈ M, a ∈ W.D) ∧
      ∀ s ∈ B, ∀ w ∈ W.U, s*w ∈ W.U → ∀ a ∈ V, ∀ c ∈ V,
        c * W.σ (s*w) * (a*W.σ w)⁻¹ ∈ M * W.σ.middle B * M := by
  let Z := W.liftSites * W.liftSites⁻¹ * (B.image W.σ)⁻¹
  refine ⟨(V⁻¹ ∪ V*Z).filter (· ∈ W.D),fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro s hs w hw ht a ha c hc
  let d := W.σ (s*w) * (W.σ w)⁻¹ * (W.σ s)⁻¹
  have hd : d ∈ Z := Finset.mul_mem_mul (Finset.mul_mem_mul
      (Finset.mem_image_of_mem _ ht) (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hw)))
    (Finset.inv_mem_inv (Finset.mem_image_of_mem _ hs))
  have he : a⁻¹ ∈ (V⁻¹ ∪ V*Z).filter (· ∈ W.D) := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.inv_mem_inv ha),W.D.inv_mem (hV a ha)⟩
  have hf : c*d ∈ (V⁻¹ ∪ V*Z).filter (· ∈ W.D) := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mul_mem_mul hc hd),
      W.D.mul_mem (hV c hc) (W.defect hs hw ht)⟩
  have h := Finset.mul_mem_mul (Finset.mul_mem_mul hf (W.σ.mid hs)) he
  simpa [d,mul_assoc] using h

/-- The test set for the next rule is fixed before choosing its alphabet. -/
def Detect (V T : Finset G) (χ : Name G q → Fin W.p) :=
  ∀ K' K : Subgroup G, ∀ z, Valid K' K T z → ∀ s ∈ B, ∀ w ∈ W.U,
    s*w ∈ W.U → ∀ a ∈ V, ∀ c ∈ V,
    χ ((a*W.σ w) • z) = χ ((c*W.σ (s*w)) • z) → w⁻¹*(s*w) ∈ K.map ρ

theorem detection (hV : ∀ a ∈ V, a ∈ W.D) :
    ∃ T : Finset G, (∀ s ∈ T, s⁻¹ ∈ T) ∧ 1 ∈ T ∧
      ∀ q, ∃ χ : Name G q → Fin W.p, Reads G Name.see χ ∧ W.Detect V T χ := by
  obtain ⟨M,hM,h⟩ := W.close_moves hV
  obtain ⟨E,hE,hχ⟩ := W.fits M hM
  let Z := M * W.σ.middle B * M * E⁻¹
  refine ⟨symmList Z,inv_symmList Z,by simp [symmList],?_⟩
  intro q
  obtain ⟨χ,hr,hc⟩ := hχ (Name G q) (Fin q) Name.see {1}
  refine ⟨χ,hr,?_⟩
  intro K' K z hz s hs w hw ht a ha c hc' he
  let g := a*W.σ w
  let f := c*W.σ (s*w)
  have hm := h s hs w hw ht a ha c hc'
  have hu : (f*g⁻¹) • g • z = f • z := by simp [mul_smul]
  obtain ⟨e,he',hread⟩ := hc (g • z) _ hm (hu.symm ▸ he : χ (g • z) = χ ((f*g⁻¹) • g • z))
  have hv : z (e*g) = z f := by
    have rr := hread 1 (by simp)
    change Name.see (1 • (f*g⁻¹) • g • z) = _ at rr
    rw [hu,one_smul,one_smul,←mul_smul,Name.shift,Name.shift] at rr
    exact rr.symm
  have hin : f*g⁻¹*e⁻¹ ∈ symmList Z :=
    in_symmList (Finset.mul_mem_mul hm (Finset.inv_mem_inv he'))
  have hk : (e*g)⁻¹*f ∈ K := by
    have hx := hz.detect hin (e*g) (by simpa [mul_assoc] using hv)
    simpa [mul_assoc] using hx
  have h₁ : ρ a = 1 := band_le (hV a ha)
  have h₂ : ρ c = 1 := band_le (hV c hc')
  have h₃ : ρ e = 1 := hE e he'
  exact ⟨_,hk,by simp [f,g,W.σ.projects,h₁,h₂,h₃]⟩

end Layout

end SolvableHyperfinite.Charts
