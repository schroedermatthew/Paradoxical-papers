import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Paper8.OrbitOpen

/-! §5.1, Lemma 3. Choose a finite set of orbit representatives before
the finite set of possible collisions is known. A Baire point allows
the neighborhood to adapt to any such set of collisions. -/

open Set
open scoped Classical

namespace Paper8

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Outside all fixed-set frontiers, every group element fixing the
point fixes a neighborhood pointwise. -/
private theorem regular_orbit_point [Countable G] [CompactSpace X] [Nonempty X] :
    ∃ x : X, ∀ g : G, g • x = x → x ∈ interior {y : X | g • y = y} := by
  let F (g : G) := {y : X | g • y = y}
  have hc (g : G) : IsClosed (F g) := isClosed_eq (continuous_const_smul g) continuous_id
  have hd : Dense (⋂ g : G, (frontier (F g))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun g => interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc g)))
  obtain ⟨x,hx⟩ := hd.nonempty
  refine ⟨x, fun g hg => ?_⟩
  have h : x ∈ F g \ frontier (F g) := ⟨hg,mem_iInter.mp hx g⟩
  rwa [self_sdiff_frontier] at h

/-- A return of a point of a sufficiently small open set to that set
by the given element must fix the point. -/
private theorem return_fixes {x : X}
    (hx : ∀ g : G, g • x = x → x ∈ interior {y : X | g • y = y}) (g : G) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∀ y ∈ U, g • y ∈ U → g • y = y := by
  by_cases h : g • x = x
  · exact ⟨_,hx g h,isOpen_interior,fun _ hy _ => interior_subset hy⟩
  obtain ⟨V,W,hv,hw,hxv,hxw,dis⟩ := t2_separation h
  refine ⟨W ∩ (fun y : X => g • y) ⁻¹' V, ⟨hxw,hxv⟩,
    hw.inter (hv.preimage (continuous_const_smul g)), ?_⟩
  exact fun _ hy hgy => (Set.disjoint_left.mp dis hy.2 hgy.1).elim

/-- §5.1, Lemma 3. The translates by T are separated, and for each z
the B-translates of z in U are all equal. The set T is fixed before B. -/
theorem finite_neighborhood_disjoint [Countable G] [CompactSpace X] [Nonempty X]
    (A : Subgroup G) (ha : ∀ x : X, (MulAction.orbit A x).Infinite) (n : ℕ) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ A) ∧ n < T.card ∧
      ∀ B : Finset G, ∃ U P : Set X, IsOpen U ∧ IsCompact P ∧ P ⊆ U ∧ (interior P).Nonempty ∧
        (∀ y ∈ U, ∀ y' ∈ U, ∀ t ∈ T, ∀ t' ∈ T, t • y = t' • y' → t = t') ∧
        (∀ z : X, ∀ b ∈ B, ∀ b' ∈ B, b • z ∈ U → b' • z ∈ U → b • z = b' • z) := by
  obtain ⟨x,hx⟩ := regular_orbit_point (G := G) (X := X)
  let e := (ha x).natEmbedding _
  choose v hv using fun i : Fin (n+1) => MulAction.mem_orbit_iff.mp (e i.val).property
  let w (i : Fin (n+1)) : G := (v i).val
  have he (i : Fin (n+1)) : w i • x = (e i.val).val := hv i
  have hi : Function.Injective (fun i => w i • x) := by
    intro i j h
    exact Fin.ext (e.injective (Subtype.ext ((he i).symm.trans (h.trans (he j)))))
  have hw : Function.Injective w := fun _ _ h => hi (congrArg (fun g : G => g • x) h)
  obtain ⟨V,hxv,hv,sep⟩ := separate_orbit w hi
  refine ⟨Finset.univ.image w,?_,?_,fun B => ?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (v i).property
  · rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self n
  · choose W hmem hopen hfix using fun i : B × B =>
      return_fixes hx (i.2.val * i.1.val⁻¹)
    let U := V ∩ ⋂ i, W i
    have hu : IsOpen U := hv.inter (isOpen_iInter_of_finite hopen)
    have hxu : x ∈ U := ⟨hxv,mem_iInter.mpr hmem⟩
    obtain ⟨P,hp,hc,sub⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hxu)
    refine ⟨U,P,hu,hc.isCompact,sub,⟨x,mem_interior_iff_mem_nhds.mpr hp⟩,?_,?_⟩
    · intro y hy y' hy' t ht t' ht' h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht'
      exact congrArg w (sep i j y hy.1 y' hy'.1 h)
    · intro z b hb b' hb' h h'
      let i : B × B := (⟨b,hb⟩,⟨b',hb'⟩)
      have heq : (i.2.val * i.1.val⁻¹) • (b • z) = b' • z := by simp [i,mul_smul]
      have hW : (i.2.val * i.1.val⁻¹) • (b • z) ∈ W i := heq.symm ▸ mem_iInter.mp h'.2 i
      exact (hfix i _ (mem_iInter.mp h.2 i) hW).symm.trans heq

/-- The pointwise separation used to count destinations in Lemma 3. -/
theorem finite_neighborhood [Countable G] [CompactSpace X] [Nonempty X]
    (A : Subgroup G) (ha : ∀ x : X, (MulAction.orbit A x).Infinite) (n : ℕ) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ A) ∧ n < T.card ∧
      ∀ B : Finset G, ∃ U P : Set X, IsOpen U ∧ IsCompact P ∧ P ⊆ U ∧ (interior P).Nonempty ∧
        (∀ y ∈ U, ∀ t ∈ T, ∀ t' ∈ T, t • y = t' • y → t = t') ∧
        (∀ z : X, ∀ b ∈ B, ∀ b' ∈ B, b • z ∈ U → b' • z ∈ U → b • z = b' • z) := by
  obtain ⟨T,ht,hcard,hu⟩ := finite_neighborhood_disjoint A ha n
  refine ⟨T,ht,hcard,fun B => ?_⟩
  obtain ⟨U,P,ho,hc,sub,hn,sep,returns⟩ := hu B
  exact ⟨U,P,ho,hc,sub,hn,fun y hy => sep y hy y hy,returns⟩

end Paper8
