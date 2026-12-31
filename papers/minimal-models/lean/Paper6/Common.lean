import Paper6.Locus

/-! # Recovering the full array from the marked factor on D (§7.4)
Every protected site has a witness in a finite pattern, with the same
scale and center in both lifts. This fixes every reading of the row. -/

namespace Paper6.MarkStages
open Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
variable {Γ B W : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B] [MulAction Γ W]
  {S : Finset Γ} {D : Proper S} {J : ℕ → Shape Γ} {E : ℕ → Set B}
  {R : Readings Γ B W} {Y : ℕ → SubMulAction Γ W} {X : SubMulAction Γ W}
  {t : ℕ → Test Γ B} (s : MarkStages D J E R Y t)
  (lim : (X : Set W) = ⋂ n, (Y n : Set W))
  (shift : ∀ (g : Γ) w k v, R.row (g⁻¹ • w) k v = R.row w k (g*v))

include s lim shift in
theorem rows_fixed (x y : X) (same : R.mark x.val = R.mark y.val)
    (k : ℕ) (v : Γ) (hv : v ∈ ⋃ n, protectedAt J (R.mark x.val) k n) :
    R.row x.val k v = R.row y.val k v := by
  obtain ⟨_,i,hk,_,g,hg,mem⟩ := mem_iUnion.mp hv
  obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp mem
  obtain ⟨w,_,_,pattern⟩ := s.data i
  have read (z : X) (hz : g ∈ R.mark z.val i) : R.row z.val k (g*u) = R.row w k u := by
    have post : z.val ∈ Y (i+1) := mem_iInter.mp
      (show z.val ∈ ⋂ n, (Y n : Set W) by rw [← lim]; exact z.property) _
    have hc := pattern _ ((Y _).smul_mem g⁻¹ post) ((s.shift _ _ _).mpr hz)
    rw [← shift]
    exact hc.rows _ hk _ hu
  exact (read x hg).trans (read y (by rwa [← same])).symm

variable [TopologicalSpace W] [T0Space W]

include s lim shift in
theorem unique_full (obs : IsInducing R.record) (x y : X)
    (hb : R.base x.val = R.base y.val) (hm : R.mark x.val = R.mark y.val)
    (full : ∀ k v, v ∈ ⋃ n, protectedAt J (R.mark x.val) k n) : x = y := by
  apply Subtype.ext
  apply obs.injective
  unfold Readings.record
  refine Prod.ext hb (funext ?_)
  rintro ⟨v,k,(_|j)⟩
  · classical
    have he : v ∈ R.mark x.val k ↔ v ∈ R.mark y.val k := by rw [hm]
    exact if_congr he rfl rfl
  · exact congrFun (s.rows_fixed lim shift x y hm k v (full k v)) j

include s lim shift in
/-- A single invariant dense Gδ on the marked factor serves all projections. -/
theorem common_locus [Countable Γ] [ZeroDimensionalSpace B] [MulAction.IsMinimal Γ B]
    {Z : Type} [TopologicalSpace Z] [MulAction Γ Z] [BaireSpace Z]
    (obs : IsInducing R.record) (p : C(X,Z)) (onto : Function.Surjective p)
    (M : Z → ℕ → Set Γ) (marks : ∀ x : X, M (p x) = R.mark x.val)
    (op : ∀ i g, IsOpen {z | g ∈ M z i})
    (eqv : ∀ (g : Γ) z i v, v ∈ M (g • z) i ↔ g⁻¹*v ∈ M z i)
    (base : ∀ x y, p x = p y → R.base x.val = R.base y.val) :
    let U := protectedSites J M
    (∀ i, IsOpen (U i) ∧ Dense (U i)) ∧ IsGδ (⋂ i, U i) ∧ Dense (⋂ i, U i) ∧
    (∀ (g : Γ) z, z ∈ ⋂ i, U i → g • z ∈ ⋂ i, U i) ∧
    ∀ x y, p x ∈ ⋂ i, U i → p x = p y → x = y := by
  intro U
  have each (i : ℕ × Γ) : IsOpen (U i) ∧ Dense (U i) :=
    s.mark_open_dense lim obs p onto M marks op i.1 i.2
  have h := protected_dense U (fun i => (each i).1) (fun i => (each i).2)
  refine ⟨each,h.2,h.1,protection_invariant eqv,fun x y hx hxy => ?_⟩
  refine s.unique_full lim shift obs x y (base x y hxy)
    (by rw [← marks,← marks,hxy]) (fun k v => ?_)
  rw [← marks]
  exact mem_iInter.mp hx (k,v)

end Paper6.MarkStages
