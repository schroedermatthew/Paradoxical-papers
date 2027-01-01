import PolycyclicQuotients.Cells
import PolycyclicQuotients.Kernels
import SolvableProof.Descent

/-! # A chart through a kernel

Lemma 13. A chart for names on `Q` gives a chart for names on `Δ`, if the kernel of `Δ → Q` is
tractable. There is one new type, and the number of its indices is `Kernel.size π.ker D` for a
finitely generated subgroup `D` of the kernel. So it is bounded if all these numbers are. The new
chart serves pairs `(L,K)`: the old chart has to serve the image of `K`, and elements of this image
need short lifts in `L`. -/

noncomputable section
namespace PolycyclicQuotients
open MetabelianHyperfinite
open SolvableHyperfinite.Charts (Kernel Span Returns)
open scoped Classical Pointwise

section Passage
variable {Δ Q : Type} [Group Δ] [Group Q] [Countable Δ] [Countable Q] {π : Δ →* Q}

/-- **Lemma 13.** -/
theorem passage (sur : Function.Surjective π) (ker : Kernel π.ker) (L : ProperIntegerLength Δ)
    {I : Type} [Finite I] {c : I → ℕ} {P R : I → Finset Q} {M : Set (Subgroup Q × Subgroup Q)}
    {T : Finset Q} (h : IsChart ⊤ c P R M T) : ∃ C : Finset Q, ∀ m, ∃ D ≤ π.ker, D.FG ∧ ∃ b,
      ∀ P' : Option I → Finset Δ,
        (∀ i, ∀ g ∈ P' (some i), Span π.ker L m g ∧ π g ∈ P i) →
        ∃ (R' : Option I → Finset Δ) (T' : Finset Δ),
          IsChart ⊤ (fun i : Option I => i.elim (Kernel.size π.ker D) c) P' R'
            {p | (p.2.map π,p.2.map π) ∈ M ∧ Returns π L m C p.1 p.2} T' ∧
          ∀ i, (∀ g ∈ R' (some i), π g ∈ R i) ∧
            ∀ g ∈ (R' (some i))⁻¹ * R' (some i), Span π.ker L b g := by
  obtain ⟨Z₀⟩ := chart h
  obtain ⟨Z⟩ := SolvableHyperfinite.Charts.focus Z₀
  refine ⟨Z.C,fun m => ?_⟩
  obtain ⟨W⟩ := SolvableHyperfinite.Charts.layout sur L Z.B Z.C m
  refine ⟨W.D,SolvableHyperfinite.Charts.band_le,SolvableHyperfinite.Charts.band_fg _ _ _,
    W.m+2*(W.r+2*W.m),fun P' hP => ?_⟩
  obtain ⟨V,Y,hV,⟨N⟩⟩ := Z.combine (P' := P') W
    (M' := {p | (p.2.map π,p.2.map π) ∈ M ∧ Returns π L m Z.C p.1 p.2}) (fun _ _ h => h)
    fun i g hg => (hP i g hg).symm
  refine ⟨Z.childReps W V Y,N.T,typed N,fun i => ⟨fun g hg => ?_,fun g hg => ?_⟩⟩
  · change g ∈ V * (R i).image W.σ at hg
    obtain ⟨a,ha,s,hs,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    have e : π a = 1 := SolvableHyperfinite.Charts.band_le (hV a ha)
    rw [map_mul,e,one_mul,W.σ.projects]
    exact hv
  · obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨u',hu',rfl⟩ := Finset.mem_inv.mp hu
    change u' ∈ V * (R i).image W.σ at hu'
    change v ∈ V * (R i).image W.σ at hv
    obtain ⟨a,ha,s,hs,rfl⟩ := Finset.mem_mul.mp hu'
    obtain ⟨a',ha',s',hs',rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hs'
    exact (SolvableHyperfinite.Charts.cost_bound W (hV _ ha') (hV _ ha)
      (W.mem_U (Z.sub' (Z.sub (Z.mem i hw')))) (W.mem_U (Z.sub' (Z.sub (Z.mem i hw))))).1

end Passage

end PolycyclicQuotients
