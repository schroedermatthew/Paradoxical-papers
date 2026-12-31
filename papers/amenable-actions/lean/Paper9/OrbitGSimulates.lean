import Paper9.OrbitGPrincipal

/-! Large enough finitely generated subgroups see the entire
conjugation action on the normal subgroup. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G K P L : Type} [Group G] [Group K] [Group P] [Group L]

theorem stage [Countable G] (F : Finset G) : ∃ n, ∀ g ∈ F, g ∈ chain G n := by
  refine ⟨F.sup idx + 1,fun g h => chain_mem G _ _ (Nat.lt_succ_of_le ?_)⟩
  exact Finset.le_sup h

theorem covers_range [Countable G] (A : Subgroup G) (f : A →* P)
    [IsMulFG f.range] : ∃ k, ∀ x : A, ∃ y : A, y.val ∈ chain G k ∧ f y = f x := by
  obtain ⟨F,e⟩ := Subgroup.exists_of_isMulFG f.range
  have h (p : F) : ∃ y : A, f y = p.val := by
    change p.val ∈ f.range
    rw [← e]
    exact Subgroup.subset_closure p.property
  choose a ha using h
  obtain ⟨k,hk⟩ := stage (Finset.univ.image (fun p => (a p).val))
  have le : f.range ≤ ((chain G k).subgroupOf A).map f := by
    rw [← e]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    let p : F := ⟨x,hx⟩
    exact ⟨a p,hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)),ha p⟩
  exact ⟨k,fun x => le (show f x ∈ f.range from ⟨x,rfl⟩)⟩

theorem simulates_product [Countable G] (H : Subgroup G) [H.FiniteIndex]
    (e : (P × L) ≃* H) (p : VirtuallyPolycyclic P)
    (J : Subgroup G) (M : Subgroup G) [M.Normal]
    (le : M ≤ ((MonoidHom.snd P L).comp e.symm.toMonoidHom).ker.map H.subtype) :
    ∃ k, Simulates M J (chain J k) := by
  let A := H.subgroupOf J
  let j : A →* H := (J.subtype.comp A.subtype).codRestrict H fun x => x.property
  let f := (MonoidHom.fst P L).comp (e.symm.toMonoidHom.comp j)
  have := p.all_fg f.range
  obtain ⟨k,hk⟩ := covers_range A f
  obtain ⟨T,_,rep⟩ := representatives A
  obtain ⟨m,hm⟩ := stage T
  refine ⟨max k m,fun g => ?_⟩
  obtain ⟨t,ht,x,rfl⟩ := rep g
  obtain ⟨y,hy,eq⟩ := hk x
  exact ⟨y.val*t,Subgroup.mul_mem _ (chain_mono _ (le_max_left _ _) hy)
    (chain_mono _ (le_max_right _ _) (hm _ ht)),fun u hu => by
      obtain ⟨a,ha,ea⟩ := le (Subgroup.Normal.conj_mem _ hu t.val)
      have b := product_commute H e (g := j x) (h := j y) eq.symm (x := a) ha
      change x.val.val * H.subtype a * x.val.val⁻¹ = y.val.val * H.subtype a * y.val.val⁻¹ at b
      rw [ea] at b
      simpa only [Subgroup.coe_mul,mul_inv_rev,mul_assoc] using b⟩

theorem product_subgroup [Countable G] (H : Subgroup G) [H.FiniteIndex]
    (e : (P × L) ≃* H) (p : VirtuallyPolycyclic P) (lf : LocallyFiniteGroup L) :
    ∃ M : Subgroup G, M.Normal ∧ VirtuallyPolycyclic M ∧ LocalIndex M ∧
      ∀ J : Subgroup G, ∃ k, Simulates M J (chain J k) := by
  let f := (MonoidHom.snd P L).comp e.symm.toMonoidHom
  let B := f.ker.map H.subtype
  refine ⟨B.normalCore,inferInstance,(product_ker H e p).subgroup _
    (Subgroup.inclusion_injective B.normalCore_le),core_index H f.ker (local_ker H f lf),
    fun J => simulates_product H e p J _ B.normalCore_le⟩

end Paper9.OrbitG
