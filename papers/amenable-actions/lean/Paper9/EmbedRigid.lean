import Paper9.EmbedPoly
import Paper9.StabilizerFirst

/-! Lemma 26. Local Noetherianity rules out strict containment
in a conjugate. We need only the subgroup on the conjugator and
one witness to strict containment. -/

open Filter Topology Finset
open scoped Classical Pointwise
namespace Paper9

variable {G K : Type} [Group G] [Group K]

namespace LocallyVirtuallyPolycyclic

theorem subgroup (p : LocallyVirtuallyPolycyclic G) (f : K →* G) (h : Function.Injective f) :
    LocallyVirtuallyPolycyclic K := by
  intro H fg
  exact (p (H.map f) inferInstance).subgroup (f.subgroupMap H)
    fun x y e => Subtype.ext (h (congrArg Subtype.val e))

theorem image (p : LocallyVirtuallyPolycyclic G) (f : G →* K) (h : Function.Surjective f) :
    LocallyVirtuallyPolycyclic K := by
  intro H fg
  obtain ⟨S,hs⟩ := Subgroup.exists_of_isMulFG H
  obtain ⟨T,rfl⟩ := Finset.subset_range_iff.mp (show (S : Set K) ⊆ Set.range f from fun x _ => h x)
  let D := Subgroup.closure (↑T : Set G)
  have d : VirtuallyPolycyclic D := p _ (Subgroup.isMulFG_iff.mpr ⟨T,rfl⟩)
  have e : D.map f = H := by unfold D; rw [MonoidHom.map_closure,← coe_image,hs]
  rw [← e]
  exact d.image _ (f.subgroupMap_surjective D)

theorem residue (p : LocallyVirtuallyPolycyclic G) (H : Subgroup G) :
    LocallyVirtuallyPolycyclic (Embed.Residue H) :=
  (p.subgroup _ (Embed.Norm H).subtype_injective).image _ (QuotientGroup.mk'_surjective _)

theorem stationary (p : VirtuallyPolycyclic G) (C : ℕ → Subgroup G) (h : Monotone C) :
    ∃ n, C (n+1) ≤ C n := by
  have := p.all_fg (⨆ n, C n)
  obtain ⟨T,ht⟩ := Subgroup.exists_of_isMulFG (⨆ n, C n)
  have e : ∀ᶠ n in atTop, ∀ g ∈ T, g ∈ C n := by
    refine T.eventually_all.mpr fun g hg => ?_
    have a : g ∈ ⨆ n, C n := by rw [← ht]; exact Subgroup.subset_closure hg
    obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed h.directed_le).mp a
    exact (eventually_ge_atTop i).mono fun _ le => h le hi
  obtain ⟨n,hn⟩ := e.exists
  refine ⟨n,(le_iSup C (n+1)).trans ?_⟩
  rw [← ht]
  exact (Subgroup.closure_le _).mpr fun g hg => hn _ hg

theorem rigid (p : LocallyVirtuallyPolycyclic G) : Embed.Rigid G := by
  intro t H h
  let a := MulAut.conj t
  obtain ⟨v,hv,nv⟩ := Set.exists_of_ssubset (show (H : Set G) ⊂ a • H from h)
  let D := Subgroup.closure ({v,t} : Set G)
  have d : VirtuallyPolycyclic D := p D (Subgroup.isMulFG_iff.mpr ⟨{v,t},by simp [D]⟩)
  have td : t ∈ D := Subgroup.subset_closure (by simp)
  have entry (n : ℕ) : a ^ n • v ∈ D := by
    induction n with
    | zero => rw [pow_zero,one_smul]; exact Subgroup.subset_closure (by simp)
    | succ n ih =>
      rw [pow_succ',mul_smul]
      exact D.mul_mem (D.mul_mem td ih) (D.inv_mem td)
  let C := fun n : ℕ => (a ^ n • H).subgroupOf D
  have mono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change x.val ∈ a ^ (n+1) • H
    rw [pow_succ,mul_smul]
    exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h.le) hx
  obtain ⟨n,hn⟩ := stationary d C mono
  have b : (⟨_,entry n⟩ : D) ∈ C (n+1) := by
    change a ^ n • v ∈ a ^ (n+1) • H
    rw [pow_succ,mul_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hv
  have c : a ^ n • v ∈ a ^ n • H := hn b
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul] at c
  exact nv c

end LocallyVirtuallyPolycyclic
end Paper9
