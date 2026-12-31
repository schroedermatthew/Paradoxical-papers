import Paper8.TowerDefs

/-! §3. In an infinite compact minimal space, a nonempty open set can
accommodate any fixed finite number of disjoint copies of some open set. -/

open Set
namespace Paper8

variable {G X : Type} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [Infinite X] [MulAction G X] [ContinuousConstSMul G X]
  (hmin : ∀ (x : X) (V : Set X), IsOpen V → V.Nonempty → ∃ g : G, g • x ∈ V)

include hmin
omit [T2Space X] in
theorem open_infinite {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : V.Infinite := by
  let U (g : G) := (fun x : X => g • x) ⁻¹' V
  have ho (g : G) : IsOpen (U g) := hv.preimage (continuous_const_smul _)
  have hc : univ ⊆ ⋃ g, U g := fun x _ => mem_iUnion.mpr (hmin x V hv hne)
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho hc
  intro hf
  apply (infinite_univ (α := X))
  exact (F.finite_toSet.biUnion (t := U) (fun g _ =>
    hf.preimage (MulAction.injective g).injOn)).subset hF

theorem disjoint_translates (p : ℕ) {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ (O : Set X) (v : Fin p → G), IsOpen O ∧ O.Nonempty ∧
      (∀ i x, x ∈ O → v i • x ∈ V) ∧
      ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j := by
  induction p generalizing V with
  | zero => exact ⟨V,Fin.elim0,hv,hne,fun i => i.elim0,fun i => i.elim0⟩
  | succ p ih =>
    obtain ⟨x,hx⟩ := hne
    have htwo : ∃ y ∈ V, y ≠ x := by
      by_contra! h
      exact open_infinite hmin hv ⟨x,hx⟩ ((finite_singleton x).subset fun y hy => h y hy)
    obtain ⟨y,hy,hyx⟩ := htwo
    obtain ⟨L,R,hl,hr,hyl,hxr,hd⟩ := t2_separation hyx
    obtain ⟨W,w,hw,⟨z,hz⟩,inside,sep⟩ := ih (hv.inter hr) ⟨x,hx,hxr⟩
    obtain ⟨a,ha⟩ := hmin z (V ∩ L) (hv.inter hl) ⟨y,hy,hyl⟩
    let O := W ∩ (fun t : X => a • t) ⁻¹' (V ∩ L)
    refine ⟨O,Fin.cons a w,hw.inter ((hv.inter hl).preimage (continuous_const_smul _)),
      ⟨z,hz,ha⟩, ?_, ?_⟩
    · intro i t ht
      cases i using Fin.cases with
      | zero => exact ht.2.1
      | succ j => exact (inside j t ht.1).1
    · intro i j t u ht hu eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · rename_i j
        change a • t = w j • u at eq
        exact (disjoint_left.mp hd ht.2.2 (by change a • t ∈ R; rw [eq]; exact (inside j u hu.1).2)).elim
      · rename_i i
        change w i • t = a • u at eq
        exact (disjoint_left.mp hd hu.2.2 (by change a • u ∈ R; rw [← eq]; exact (inside i t ht.1).2)).elim
      · exact congrArg Fin.succ (sep _ _ _ _ ht.1 hu.1 eq)

end Paper8
