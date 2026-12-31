import Paper9.GermLocal

/-! A finite family of disjoint sheets near any nonsingleton
class. On the chosen base the restricted class size drops strictly. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable {J : Type}

structure Frame (E : Tame X) (s : Set X) (x : X) (J : Type) where
  t : J → H X
  O : Set X
  o : IsOpen O
  xo : x ∈ O
  os : O ⊆ s
  move : ∀ j z, E.r z (t j z)
  into : ∀ j z, z ∈ O → t j z ∈ s
  spans : ∀ y ∈ slice E s x, ∃ j, t j x = y
  disj : ∀ {j k z w}, z ∈ O → w ∈ O → t j z = t k w → j = k
  extra : ∀ z ∈ O, ∃ y ∈ slice E s z, y ∉ O

variable [T2Space X] [ZeroDimensionalSpace X]

theorem frame (hs : IsClopen s) {x y} (hx : x ∈ s) (hy : y ∈ s) (r : E.r x y) (ne : x ≠ y) :
    Nonempty (Frame E s x (slice E s x)) := by
  let J := ↥(slice E s x)
  let : Finite J := (slice_finite E s x).to_subtype
  choose t ht mt using fun j : J => E.move x j.1 j.2.2
  obtain ⟨V,hV,dis⟩ := (slice_finite E s x).t2_separation
  have loc : ∀ᶠ z in 𝓝 x, ∀ j : J, t j z ∈ s ∩ V j := by
    refine eventually_all.mpr fun j => (t j).continuous.continuousAt.eventually
      (((hs.2.inter (hV j).2).mem_nhds ?_) : (s ∩ V j : Set X) ∈ 𝓝 (t j x))
    rw [ht]; exact ⟨j.2.1,(hV j).1⟩
  obtain ⟨O,hO,xo,sub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (inter_mem loc ((hs.2.inter (hV x).2).mem_nhds ⟨hx,(hV x).1⟩))
  refine ⟨⟨t,O,hO.2,xo,fun _ h => (sub h).2.1,mt,fun j _ h => ((sub h).1 j).1,
    fun z hz => ⟨⟨z,hz⟩,ht _⟩,?_,?_⟩⟩
  · intro j k z w hz hw e
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (dis j.2 k.2 hn) (((sub hz).1 j).2)
      (by rw [e]; exact ((sub hw).1 k).2)
  · intro z hz
    let j : J := ⟨y,hy,r⟩
    exact ⟨_,⟨((sub hz).1 j).1,mt j z⟩,fun bad =>
      disjoint_left.mp (dis (show x ∈ slice E s x from ⟨hx,E.eqv.refl _⟩) j.2 ne)
        (sub bad).2.2 (((sub hz).1 j).2)⟩

variable [LocallyCompactSpace X] [E.Proper]

omit [T2Space X] [ZeroDimensionalSpace X] [LocallyCompactSpace X] [E.Proper] in
theorem Frame.drop {x : X} (F : Frame E s x J) (sub : u ⊆ F.O)
    (z) (hz : z ∈ u) : (slice E u z).ncard < (slice E s z).ncard := by
  obtain ⟨y,hy,yn⟩ := F.extra z (sub hz)
  exact ncard_lt_ncard ⟨fun _ h => ⟨F.os (sub h.1),h.2⟩,fun h => yn (sub (h hy).1)⟩
    (slice_finite E s z)

theorem Frame.refine [Finite J] {I : Type} [Finite I] (A : I → Atlas E s)
    (hs : IsClopen s) {x : X} (hx : x ∈ s) (F : Frame E s x J) :
    ∃ u v, u ⊆ F.O ∧ v ⊆ s ∧ Sat E s v ∧ x ∈ v ∧
      ∃ L : Levels E u v J, ∀ i, Nonempty (Links (A i) L) := by
  obtain ⟨r,c,B,hB,xb,bo,chart,tar,agree⟩ := small_links A x F.o F.xo F.t
    (fun j => F.into j _ F.xo)
  have sub : slice E s x ⊆ ⋃ j, F.t j '' B := by
    intro y hy
    obtain ⟨j,hj⟩ := F.spans _ hy
    exact mem_iUnion.mpr ⟨j,x,xb,hj⟩
  obtain ⟨v,hv,vs,sat,xv,vb⟩ := shrink hs hx (isOpen_iUnion fun j => (F.t j).isOpenMap _ hB.2) sub
  let u := B ∩ v
  have uo : u ⊆ F.O := fun _ h => bo h.1
  have inside (j z) (hz : z ∈ u) : F.t j z ∈ v := sat hz.2 (F.into j _ (uo hz)) (F.move j z)
  have back (j y) (hy : y ∈ v) (ho : y ∈ F.t j '' F.O) : (F.t j).symm y ∈ u := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (vb hy)
    obtain ⟨z,hz,rfl⟩ := hk
    obtain ⟨w,hw,e⟩ := ho
    have eq := F.disj hw (bo hz) e
    subst k
    rw [Homeomorph.symm_apply_apply]
    exact ⟨hz,sat hy (F.os (bo hz)) (E.eqv.symm (F.move j _))⟩
  have cover (y) (hy : y ∈ v) : ∃ j z, z ∈ u ∧ F.t j z = y := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (vb hy)
    exact ⟨j,_,back j _ hy (image_mono bo hj),(F.t j).apply_symm_apply _⟩
  let L : Levels E u v J := ⟨hB.inter hv,hv,F.t,F.move,inside,cover,
    fun hz hw e => F.disj (uo hz) (uo hw) e⟩
  have target (i j z) (hz : z ∈ u) : (F.t j).symm (c i j (F.t (r i j) z)) ∈ u := by
    obtain ⟨_,hs',rel⟩ := (A i).ends (chart i j z hz.1)
    exact back _ _ (sat (inside _ z hz) hs' rel) (tar i j z hz.1)
  refine ⟨u,v,uo,vs,sat,xv,L,fun i => ⟨⟨r i,c i,fun j _ hz => chart i j _ hz.1,target i,?_⟩⟩⟩
  intro j k z w hz hw h
  apply agree i j k _ _ (target i j z hz).1 (target i k w hw).1
  simpa only [Homeomorph.apply_symm_apply] using h

end Paper9.Germ
