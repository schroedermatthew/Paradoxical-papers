import Paper6.MarkLimit
import Paper6.UniqueLifts

/-! # The common protection locus and the exceptional point (§§7.4–7.5)
The same criterion works for all subsets of rows, including the empty set. -/
namespace Paper6
open Set Topology Paper5.Reduction Paper5.Reduction.Shapes TopologicalSpace
variable {Γ R W : Type} [Group Γ] {J : ℕ → Shape Γ}

def protectedSites (J : ℕ → Shape Γ) (M : R → ℕ → Set Γ) (i : ℕ × Γ) : Set R :=
  {r | i.2 ∈ ⋃ n, protectedAt J (M r) i.1 n}

theorem shift_protected [MulAction Γ R] {M : R → ℕ → Set Γ}
    (eqv : ∀ (g : Γ) y i v, v ∈ M (g • y) i ↔ g⁻¹ * v ∈ M y i)
    (g : Γ) (y : R) (k n : ℕ) (v : Γ)
    (hv : g⁻¹ * v ∈ protectedAt J (M y) k n) :
    v ∈ protectedAt J (M (g • y)) k n := by
  obtain ⟨i,hk,hi,a,ha,hv⟩ := hv
  obtain ⟨u,hu,h⟩ := (mem_hole J _ _ _).mp hv
  refine ⟨i,hk,hi,g*a,(eqv _ _ _ _).mpr (by simpa), (mem_hole J _ _ _).mpr ⟨u,hu,?_⟩⟩
  rw [mul_assoc,h,mul_inv_cancel_left]

theorem protection_invariant [MulAction Γ R] {M : R → ℕ → Set Γ}
    (eqv : ∀ (g : Γ) y i v, v ∈ M (g • y) i ↔ g⁻¹ * v ∈ M y i)
    (g : Γ) (y : R) (hy : y ∈ ⋂ i, protectedSites J M i) :
    g • y ∈ ⋂ i, protectedSites J M i := by
  refine mem_iInter.mpr fun ⟨k,v⟩ => ?_
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hy (k,g⁻¹*v))
  exact mem_iUnion.mpr ⟨n,shift_protected eqv g y k n v hn⟩

variable {S : Finset Γ} {D : Proper S}

/-- A finite protected component cannot contain the whole expanding graph. -/
theorem outside {n h : ℕ} {M : ℕ → Set Γ} (G : EdgeCounts D)
    (hr : Geometry D J n) (hs : Separated D J M n)
    {η : ℝ} (pos : 0 < η) (he : G.Expands η)
    (hc : ∀ i < n, ∀ g ∈ M i, Incident G (hole J g i) h) :
    ∃ v, v ∉ protectedAt J M 0 n := by
  classical
  by_contra! all
  let P := protectedAt J M 0 n
  let rel (x y : Γ) := G.mult x y ≠ 0 ∧ y ∈ P
  let U := {x : Γ | Relation.ReflTransGen rel 1 x}
  obtain ⟨T,_,sub⟩ := (protected14 hr hs he hc 0).2.2 1 (all 1)
  have f : U.Finite := T.finite_toSet.subset sub
  have b : G.boundary f.toFinset = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y _
    split
    next hy =>
      by_contra e
      exact hy (f.mem_toFinset.mpr ((show Relation.ReflTransGen rel 1 x from
        f.mem_toFinset.mp hx).tail (show rel x y from ⟨e,all y⟩)))
    next => rfl
  have nz := Finset.card_pos.mpr (show f.toFinset.Nonempty from
    ⟨1,f.mem_toFinset.mpr Relation.ReflTransGen.refl⟩)
  have lb := he f.toFinset
  rw [b,Nat.cast_zero] at lb
  exact (mul_pos pos (by exact_mod_cast nz : (0:ℝ) < f.toFinset.card)).not_ge lb

variable [TopologicalSpace W] [MulAction Γ W]

/-- The same point of the limit leaves the identity available in every row.
Only finite-stage component bounds are used. -/
theorem common_exterior [CompactSpace W] {Y : ℕ → SubMulAction Γ W}
    (cl : ∀ n, IsClosed (Y n : Set W)) (dec : ∀ n, (Y (n+1) : Set W) ⊆ Y n)
    (ne : ∀ n, (Y n : Set W).Nonempty)
    (M : W → ℕ → Set Γ) (op : ∀ i v, IsOpen {w | v ∈ M w i})
    (eqv : ∀ (g : Γ) y i v, v ∈ M (g • y) i ↔ g⁻¹ * v ∈ M y i)
    (ext : ∀ n, ∀ y ∈ Y n, ∃ v, v ∉ protectedAt J (M y) 0 n) :
    ∃ y ∈ ⋂ n, (Y n : Set W), ∀ k, 1 ∉ ⋃ n, protectedAt J (M y) k n := by
  let A (n : ℕ) : Set W := {y | 1 ∈ protectedAt J (M y) 0 n}
  have openA (n) : IsOpen (A n) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨i,hk,hi,g,hg,hv⟩
    exact Filter.mem_of_superset ((op i g).mem_nhds hg) fun _ h => ⟨i,hk,hi,g,h,hv⟩
  have down (n) : A n ⊆ A (n+1) := by
    rintro y ⟨i,hk,hi,h⟩
    exact ⟨i,hk,by omega,h⟩
  have has (n) : ((Y n : Set W) ∩ (A n)ᶜ).Nonempty := by
    obtain ⟨y,hy⟩ := ne n
    obtain ⟨v,hv⟩ := ext n y hy
    refine ⟨v⁻¹ • y,(Y n).smul_mem _ hy,fun h => hv ?_⟩
    have h' := shift_protected (J := J) eqv v (v⁻¹ • y) 0 n v (by rw [inv_mul_cancel]; exact h)
    simpa using h'
  obtain ⟨y,hy⟩ := exterior_point (fun n => (Y n : Set W) ∩ (A n)ᶜ)
    (fun n => (cl n).inter (openA n).isClosed_compl)
    (fun n => inter_subset_inter (dec n) (compl_subset_compl.mpr (down n))) has
  refine ⟨y,mem_iInter.mpr (fun n => (hy n).1),fun k hk => ?_⟩
  obtain ⟨n,i,_,hi,hv⟩ := mem_iUnion.mp hk
  exact (hy n).2 ⟨i,Nat.zero_le _,hi,hv⟩

end Paper6
