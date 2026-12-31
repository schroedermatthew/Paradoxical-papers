import Paper3.AssemblyAdd

/-!
# Paper 3, §7.2: Colored pieces and building `colorGraphOfPieces` with acyclicity & regularity
-/

noncomputable section
open Classical Filter Topology
open Paper3.BaireCompletion

namespace Paper3
namespace Assembly

/-! ### 2. Gluing colored clopen pieces of a forest family into a `ColorGraph` -/

/-- A colored clopen piece of a `NamedMatching` in `M : ι → NamedMatching X` for building a
`ColorGraph` with `d + 1` colors from an `IsForestFamily`. -/
structure ColoredPiece {X ι : Type*} [TopologicalSpace X] (M : ι → NamedMatching X) (d : ℕ) where
  idx : ι
  dom : {S : Set X // IsClopen S}
  sub_dom : dom.1 ⊆ (M idx).dom.1
  col : Fin (d + 1)

namespace ColoredPiece

variable {X ι : Type*} [TopologicalSpace X] {M : ι → NamedMatching X} {d : ℕ}

/-- Image of a colored piece under its underlying matching homeomorphism. -/
def rng (p : ColoredPiece M d) : {S : Set X // IsClopen S} :=
  let S : Set (M p.idx).dom.1 := Subtype.val ⁻¹' p.dom.1
  have hS : IsClopen S := p.dom.2.preimage continuous_subtypeVal
  let T : Set (M p.idx).rng.1 := (M p.idx).equiv '' S
  have hT : IsClopen T := ⟨(M p.idx).equiv.isClosedMap _ hS.isClosed,
    (M p.idx).equiv.isOpenMap _ hS.isOpen⟩
  ⟨Subtype.val '' T,
   ⟨(M p.idx).rng.2.isClosed.isClosedMap_subtypeVal _ hT.isClosed,
    (M p.idx).rng.2.isOpen.isOpenMap_subtypeVal _ hT.isOpen⟩⟩

theorem mem_rng_iff (p : ColoredPiece M d) (y : X) :
    y ∈ p.rng.1 ↔ ∃ (hy : y ∈ (M p.idx).rng.1), ((M p.idx).equiv.symm ⟨y, hy⟩).1 ∈ p.dom.1 := by
  simp only [rng, Set.mem_image, Set.mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨y', hy', ⟨x, hxD, hxp, hfx⟩, rfl⟩
    refine ⟨hy', ?_⟩
    rw [← hfx]
    simpa using hxp
  · rintro ⟨hy, hdom⟩
    let a := (M p.idx).equiv.symm ⟨y, hy⟩
    refine ⟨y, hy, ⟨a.1, a.2, hdom, (M p.idx).equiv.apply_symm_apply ⟨y, hy⟩⟩, rfl⟩

theorem apply_mem_rng (p : ColoredPiece M d) {x : X} (hx : x ∈ p.dom.1) :
    ((M p.idx).equiv ⟨x, p.sub_dom hx⟩).1 ∈ p.rng.1 :=
  (p.mem_rng_iff _).mpr ⟨((M p.idx).equiv ⟨x, p.sub_dom hx⟩).2, by simpa using hx⟩

theorem symm_mem_dom (p : ColoredPiece M d) {y : X} (hy : y ∈ p.rng.1) :
    ((M p.idx).equiv.symm ⟨y, ((p.mem_rng_iff y).mp hy).1⟩).1 ∈ p.dom.1 :=
  ((p.mem_rng_iff y).mp hy).2

theorem rng_sub (p : ColoredPiece M d) : p.rng.1 ⊆ (M p.idx).rng.1 := fun y hy =>
  ((p.mem_rng_iff y).mp hy).1

/-- Homeomorphism between `p.dom.1` and `p.rng.1` induced by `M p.idx`. -/
def equiv (p : ColoredPiece M d) : p.dom.1 ≃ₜ p.rng.1 where
  toFun := fun ⟨x, hx⟩ => ⟨((M p.idx).equiv ⟨x, p.sub_dom hx⟩).1, p.apply_mem_rng hx⟩
  invFun := fun ⟨y, hy⟩ => ⟨((M p.idx).equiv.symm ⟨y, p.rng_sub hy⟩).1, p.symm_mem_dom hy⟩
  left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
    change ((M p.idx).equiv.symm ((M p.idx).equiv ⟨x, p.sub_dom hx⟩)).1 = x
    exact congrArg Subtype.val ((M p.idx).equiv.left_inv ⟨x, p.sub_dom hx⟩))
  right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
    change ((M p.idx).equiv ((M p.idx).equiv.symm ⟨y, p.rng_sub hy⟩)).1 = y
    exact congrArg Subtype.val ((M p.idx).equiv.right_inv ⟨y, p.rng_sub hy⟩))
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtypeVal.comp ((M p.idx).equiv.continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal _))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtypeVal.comp ((M p.idx).equiv.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal _))) _

end ColoredPiece

/-- Glue a finite family of `ColoredPiece`s of a bipartite `IsForestFamily` into a
`ColorGraph X (Fin (d + 1))`. -/
def colorGraphOfPieces {X ι PIdx : Type*} [TopologicalSpace X] [Fintype PIdx] {d : ℕ}
    (side : X → Bool) (side_lc : IsLocallyConstant side)
    (M : ι → NamedMatching X) (hFor : IsForestFamily M)
    (hM0 : ∀ i, (M i).dom.1 ⊆ {x | side x = false})
    (hM1 : ∀ i, (M i).rng.1 ⊆ {x | side x = true})
    (pieces : PIdx → ColoredPiece M d)
    (hdisj_dom : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).col = (pieces p₂).col →
      Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1)
    (hdisj_rng : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).col = (pieces p₂).col →
      Disjoint (pieces p₁).rng.1 (pieces p₂).rng.1)
    (hdisj_same : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).idx = (pieces p₂).idx →
      Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1) :
    ColorGraph X (Fin (d + 1)) := by
  let A (c : Fin (d + 1)) : Set X := ⋃ p ∈ Finset.univ.filter (fun p : PIdx => (pieces p).col = c), (pieces p).dom.1
  let B (c : Fin (d + 1)) : Set X := ⋃ p ∈ Finset.univ.filter (fun p : PIdx => (pieces p).col = c), (pieces p).rng.1
  have hAcl : ∀ c, IsClopen (A c) := fun c => isClopen_biUnion_finset fun p _ => (pieces p).dom.2
  have hBcl : ∀ c, IsClopen (B c) := fun c => isClopen_biUnion_finset fun p _ => (pieces p).rng.2
  have hA0 : ∀ c, A c ⊆ {x | side x = false} := fun c x hx => by
    simp only [A, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨p, _, hxp⟩
    exact hM0 (pieces p).idx ((pieces p).sub_dom hxp)
  have hB1 : ∀ c, B c ⊆ {x | side x = true} := fun c y hy => by
    simp only [B, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨p, _, hyp⟩
    exact hM1 (pieces p).idx ((pieces p).rng_sub hyp)
  have hA_uniq : ∀ c (x : X), x ∈ A c → ∃! p : PIdx, (pieces p).col = c ∧ x ∈ (pieces p).dom.1 := by
    intro c x hx
    simp only [A, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨p, hpc, hxp⟩
    refine ⟨p, ⟨hpc, hxp⟩, fun q ⟨hqc, hxq⟩ => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_dom q p hne (hqc.trans hpc.symm)) hxq hxp
  have hB_uniq : ∀ c (y : X), y ∈ B c → ∃! p : PIdx, (pieces p).col = c ∧ y ∈ (pieces p).rng.1 := by
    intro c y hy
    simp only [B, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨p, hpc, hyp⟩
    refine ⟨p, ⟨hpc, hyp⟩, fun q ⟨hqc, hyq⟩ => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_rng q p hne (hqc.trans hpc.symm)) hyq hyp
  let fTo (c : Fin (d + 1)) (x : A c) : B c :=
    let p := Classical.choose (hA_uniq c x.1 x.2)
    have hp := (Classical.choose_spec (hA_uniq c x.1 x.2)).1
    ⟨((pieces p).equiv ⟨x.1, hp.2⟩).1,
     Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, ((pieces p).equiv ⟨x.1, hp.2⟩).2⟩⟩
  let fInv (c : Fin (d + 1)) (y : B c) : A c :=
    let p := Classical.choose (hB_uniq c y.1 y.2)
    have hp := (Classical.choose_spec (hB_uniq c y.1 y.2)).1
    ⟨((pieces p).equiv.symm ⟨y.1, hp.2⟩).1,
     Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, ((pieces p).equiv.symm ⟨y.1, hp.2⟩).2⟩⟩
  have hfTo_eq : ∀ (c : Fin (d + 1)) (p : PIdx) (hpc : (pieces p).col = c) (x : A c) (hxp : x.1 ∈ (pieces p).dom.1),
      (fTo c x).1 = ((M (pieces p).idx).equiv ⟨x.1, (pieces p).sub_dom hxp⟩).1 := by
    intro c p hpc x hxp
    have hch : Classical.choose (hA_uniq c x.1 x.2) = p :=
      ((Classical.choose_spec (hA_uniq c x.1 x.2)).2 p ⟨hpc, hxp⟩).symm
    have h : ∀ (q : PIdx) (hq : x.1 ∈ (pieces q).dom.1), q = p →
        ((pieces q).equiv ⟨x.1, hq⟩).1 = ((M (pieces p).idx).equiv ⟨x.1, (pieces p).sub_dom hxp⟩).1 := by
      rintro _ _ rfl; rfl
    exact h (Classical.choose (hA_uniq c x.1 x.2)) (Classical.choose_spec (hA_uniq c x.1 x.2)).1.2 hch
  have hfInv_eq : ∀ (c : Fin (d + 1)) (p : PIdx) (hpc : (pieces p).col = c) (y : B c) (hyp : y.1 ∈ (pieces p).rng.1),
      (fInv c y).1 = ((M (pieces p).idx).equiv.symm ⟨y.1, (pieces p).rng_sub hyp⟩).1 := by
    intro c p hpc y hyp
    have hch : Classical.choose (hB_uniq c y.1 y.2) = p :=
      ((Classical.choose_spec (hB_uniq c y.1 y.2)).2 p ⟨hpc, hyp⟩).symm
    have h : ∀ (q : PIdx) (hq : y.1 ∈ (pieces q).rng.1), q = p →
        ((pieces q).equiv.symm ⟨y.1, hq⟩).1 = ((M (pieces p).idx).equiv.symm ⟨y.1, (pieces p).rng_sub hyp⟩).1 := by
      rintro _ _ rfl; rfl
    exact h (Classical.choose (hB_uniq c y.1 y.2)) (Classical.choose_spec (hB_uniq c y.1 y.2)).1.2 hch
  let f (c : Fin (d + 1)) : A c ≃ₜ B c :=
    { toFun := fTo c
      invFun := fInv c
      left_inv := fun x => by
        obtain ⟨p, ⟨hpc, hxp⟩, _⟩ := hA_uniq c x.1 x.2
        have hy : (fTo c x).1 ∈ (pieces p).rng.1 := by
          rw [hfTo_eq c p hpc x hxp]; exact (pieces p).apply_mem_rng hxp
        apply Subtype.ext
        rw [hfInv_eq c p hpc (fTo c x) hy]
        have heq : (⟨(fTo c x).1, (pieces p).rng_sub hy⟩ : (M (pieces p).idx).rng.1) =
            (M (pieces p).idx).equiv ⟨x.1, (pieces p).sub_dom hxp⟩ :=
          Subtype.ext (hfTo_eq c p hpc x hxp)
        rw [heq]; exact congrArg Subtype.val ((M (pieces p).idx).equiv.left_inv _)
      right_inv := fun y => by
        obtain ⟨p, ⟨hpc, hyp⟩, _⟩ := hB_uniq c y.1 y.2
        have hx : (fInv c y).1 ∈ (pieces p).dom.1 := by
          rw [hfInv_eq c p hpc y hyp]; exact (pieces p).symm_mem_dom hyp
        apply Subtype.ext
        rw [hfTo_eq c p hpc (fInv c y) hx]
        have heq : (⟨(fInv c y).1, (pieces p).sub_dom hx⟩ : (M (pieces p).idx).dom.1) =
            (M (pieces p).idx).equiv.symm ⟨y.1, (pieces p).rng_sub hyp⟩ :=
          Subtype.ext (hfInv_eq c p hpc y hyp)
        rw [heq]; exact congrArg Subtype.val ((M (pieces p).idx).equiv.right_inv _)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro x
        obtain ⟨p, ⟨hpc, hxp⟩, _⟩ := hA_uniq c x.1 x.2
        let U : Set (A c) := Subtype.val ⁻¹' (pieces p).dom.1
        have hUopen : IsOpen U := (pieces p).dom.2.isOpen.preimage continuous_subtypeVal
        have hEq : fTo c =ᶠ[nhds x] fun z : A c =>
            if hz : z.1 ∈ (pieces p).dom.1 then
              ⟨((pieces p).equiv ⟨z.1, hz⟩).1,
                Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩,
                  ((pieces p).equiv ⟨z.1, hz⟩).2⟩⟩
            else fTo c x := by
          filter_upwards [hUopen.mem_nhds hxp] with z hz
          have hz' : z.1 ∈ (pieces p).dom.1 := hz
          simp only [hz', ↓reduceDIte]
          exact Subtype.ext (hfTo_eq c p hpc z hz')
        have hc0 : ContinuousOn (fun z : A c =>
            if hz : z.1 ∈ (pieces p).dom.1 then
              ⟨((pieces p).equiv ⟨z.1, hz⟩).1,
                Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩,
                  ((pieces p).equiv ⟨z.1, hz⟩).2⟩⟩
            else fTo c x) U := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine (Continuous.subtype_mk (continuous_subtypeVal.comp
            ((pieces p).equiv.continuous.comp
              (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal)
                (fun z : U => z.2))))
            (fun z : U => Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩,
              ((pieces p).equiv ⟨z.1.1, z.2⟩).2⟩)).congr ?_
          rintro ⟨⟨z, hzA⟩, hzp⟩
          exact Subtype.ext (by simp [Set.domRestrict, show z ∈ (pieces p).dom.1 from hzp])
        exact (hc0.continuousAt (hUopen.mem_nhds hxp)).congr hEq.symm
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro y
        obtain ⟨p, ⟨hpc, hyp⟩, _⟩ := hB_uniq c y.1 y.2
        let U : Set (B c) := Subtype.val ⁻¹' (pieces p).rng.1
        have hUopen : IsOpen U := (pieces p).rng.2.isOpen.preimage continuous_subtypeVal
        have hEq : fInv c =ᶠ[nhds y] fun z : B c =>
            if hz : z.1 ∈ (pieces p).rng.1 then
              ⟨((pieces p).equiv.symm ⟨z.1, hz⟩).1,
                Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩,
                  ((pieces p).equiv.symm ⟨z.1, hz⟩).2⟩⟩
            else fInv c y := by
          filter_upwards [hUopen.mem_nhds hyp] with z hz
          have hz' : z.1 ∈ (pieces p).rng.1 := hz
          simp only [hz', ↓reduceDIte]
          exact Subtype.ext (hfInv_eq c p hpc z hz')
        have hc0 : ContinuousOn (fun z : B c =>
            if hz : z.1 ∈ (pieces p).rng.1 then
              ⟨((pieces p).equiv.symm ⟨z.1, hz⟩).1,
                Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩,
                  ((pieces p).equiv.symm ⟨z.1, hz⟩).2⟩⟩
            else fInv c y) U := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine (Continuous.subtype_mk (continuous_subtypeVal.comp
            ((pieces p).equiv.symm.continuous.comp
              (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal)
                (fun z : U => z.2))))
            (fun z : U => Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩,
              ((pieces p).equiv.symm ⟨z.1.1, z.2⟩).2⟩)).congr ?_
          rintro ⟨⟨z, hzB⟩, hzp⟩
          exact Subtype.ext (by simp [Set.domRestrict, show z ∈ (pieces p).rng.1 from hzp])
        exact (hc0.continuousAt (hUopen.mem_nhds hyp)).congr hEq.symm }
  refine ColorGraph.ofClopenEquivs side side_lc A B hAcl hBcl hA0 hB1 f ?_
  intro c₁ c₂ x hx1 hx2 heq
  obtain ⟨p₁, ⟨hpc₁, hxp₁⟩, _⟩ := hA_uniq c₁ x hx1
  obtain ⟨p₂, ⟨hpc₂, hxp₂⟩, _⟩ := hA_uniq c₂ x hx2
  change (fTo c₁ ⟨x, hx1⟩).1 = (fTo c₂ ⟨x, hx2⟩).1 at heq
  rw [hfTo_eq c₁ p₁ hpc₁ ⟨x, hx1⟩ hxp₁, hfTo_eq c₂ p₂ hpc₂ ⟨x, hx2⟩ hxp₂] at heq
  by_cases hidx : (pieces p₁).idx = (pieces p₂).idx
  · by_cases hp : p₁ = p₂
    · exact hpc₁.symm.trans (hp ▸ hpc₂)
    · exact (Set.disjoint_left.mp (hdisj_same p₁ p₂ hp hidx) hxp₁ hxp₂).elim
  · let w : List (ι × Bool) := [((pieces p₁).idx, false), ((pieces p₂).idx, true)]
    have hred : IsReduced w := ⟨fun h => hidx (congrArg Prod.fst h).symm, trivial⟩
    have hxD1 : x ∈ (M (pieces p₁).idx).dom.1 := (pieces p₁).sub_dom hxp₁
    have hxD2 : x ∈ (M (pieces p₂).idx).dom.1 := (pieces p₂).sub_dom hxp₂
    have hyR2 : ((M (pieces p₁).idx).equiv ⟨x, hxD1⟩).1 ∈ (M (pieces p₂).idx).rng.1 := by
      rw [heq]; exact ((M (pieces p₂).idx).equiv ⟨x, hxD2⟩).2
    have hdom : x ∈ (wordMap M w).dom.1 :=
      (ClopenPartialMap.mem_trans_dom _ _ x).mpr ⟨hxD1,
        (ClopenPartialMap.mem_trans_dom _ _ _).mpr ⟨hyR2, trivial⟩⟩
    have hfix : ((wordMap M w).equiv ⟨x, hdom⟩).1 = x := by
      change ((M (pieces p₂).idx).equiv.symm ⟨((M (pieces p₁).idx).equiv ⟨x, hxD1⟩).1, hyR2⟩).1 = x
      have hsub : (⟨((M (pieces p₁).idx).equiv ⟨x, hxD1⟩).1, hyR2⟩ : (M (pieces p₂).idx).rng.1) =
          (M (pieces p₂).idx).equiv ⟨x, hxD2⟩ := Subtype.ext heq
      rw [hsub]
      exact congrArg Subtype.val ((M (pieces p₂).idx).equiv.left_inv ⟨x, hxD2⟩)
    exact (hFor w (by simp [w]) hred x hdom hfix).elim

/-! ### 3. Properties of `colorGraphOfPieces`: action, acyclicity, regularity, and integration -/

section ColorGraphOfPiecesProps

variable {X ι PIdx : Type*} [TopologicalSpace X] [Fintype PIdx] {d : ℕ}
variable (side : X → Bool) (side_lc : IsLocallyConstant side)
variable (M : ι → NamedMatching X) (hFor : IsForestFamily M)
variable (hM0 : ∀ i, (M i).dom.1 ⊆ {x | side x = false})
variable (hM1 : ∀ i, (M i).rng.1 ⊆ {x | side x = true})
variable (pieces : PIdx → ColoredPiece M d)
variable (hdisj_dom : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).col = (pieces p₂).col →
  Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1)
variable (hdisj_rng : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).col = (pieces p₂).col →
  Disjoint (pieces p₁).rng.1 (pieces p₂).rng.1)
variable (hdisj_same : ∀ p₁ p₂, p₁ ≠ p₂ → (pieces p₁).idx = (pieces p₂).idx →
  Disjoint (pieces p₁).dom.1 (pieces p₂).dom.1)

theorem colorGraphOfPieces_active_iff (c : Fin (d + 1)) (x : X) :
    x ∈ (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).active c ↔
    ∃ p : PIdx, (pieces p).col = c ∧ (x ∈ (pieces p).dom.1 ∨ x ∈ (pieces p).rng.1) := by
  change x ∈ (⋃ p ∈ Finset.univ.filter (fun p : PIdx => (pieces p).col = c), (pieces p).dom.1) ∪
      (⋃ p ∈ Finset.univ.filter (fun p : PIdx => (pieces p).col = c), (pieces p).rng.1) ↔ _
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨p, hpc, hx⟩ | ⟨p, hpc, hx⟩)
    · exact ⟨p, hpc, Or.inl hx⟩
    · exact ⟨p, hpc, Or.inr hx⟩
  · rintro ⟨p, hpc, hx | hx⟩
    · exact Or.inl ⟨p, hpc, hx⟩
    · exact Or.inr ⟨p, hpc, hx⟩

theorem colorGraphOfPieces_turn_dom (p : PIdx) {x : X} (hx : x ∈ (pieces p).dom.1) :
    (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).turn (pieces p).col x =
      ((M (pieces p).idx).equiv ⟨x, (pieces p).sub_dom hx⟩).1 := by
  have hmemA : x ∈ ⋃ q ∈ Finset.univ.filter (fun q : PIdx => (pieces q).col = (pieces p).col), (pieces q).dom.1 :=
    Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩
  change (if h : x ∈ (⋃ q ∈ Finset.univ.filter (fun q : PIdx => (pieces q).col = (pieces p).col), (pieces q).dom.1)
    then _ else _) = _
  rw [dite_eq_left hmemA]
  have h : ∀ (q : PIdx) (hq : x ∈ (pieces q).dom.1), q = p →
      ((pieces q).equiv ⟨x, hq⟩).1 = ((M (pieces p).idx).equiv ⟨x, (pieces p).sub_dom hx⟩).1 := by
    rintro _ _ rfl; rfl
  dsimp only
  apply h
  · generalize_proofs hpf
    exact (Classical.choose_spec hpf).1.2
  · generalize_proofs hpf
    exact ((Classical.choose_spec hpf).2 p ⟨rfl, hx⟩).symm

theorem colorGraphOfPieces_turn_rng (p : PIdx) {y : X} (hy : y ∈ (pieces p).rng.1) :
    (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).turn (pieces p).col y =
      ((M (pieces p).idx).equiv.symm ⟨y, (pieces p).rng_sub hy⟩).1 := by
  let G := colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
  let x := ((M (pieces p).idx).equiv.symm ⟨y, (pieces p).rng_sub hy⟩).1
  have hx : x ∈ (pieces p).dom.1 := (pieces p).symm_mem_dom hy
  have hturn : G.turn (pieces p).col x = y := by
    rw [colorGraphOfPieces_turn_dom side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hx]
    exact congrArg Subtype.val ((M (pieces p).idx).equiv.right_inv ⟨y, (pieces p).rng_sub hy⟩)
  calc G.turn (pieces p).col y = G.turn (pieces p).col (G.turn (pieces p).col x) :=
        congrArg (G.turn (pieces p).col) hturn.symm
    _ = x := G.invol _ x

private def walkToWordAux {Y ι' : Type*} [TopologicalSpace Y] (G : ColorGraph Y (Fin (d + 1)))
    (M' : ι' → NamedMatching Y)
    (hadj : ∀ {u v : Y}, G.toSimpleGraph.Adj u v →
      ∃ ℓ : ι' × Bool, ∃ hu : u ∈ (stepMap M' ℓ).dom.1, ((stepMap M' ℓ).equiv ⟨u, hu⟩).1 = v) :
    ∀ {a b : Y}, G.toSimpleGraph.Walk a b → List (ι' × Bool)
  | _, _, .nil => []
  | _, _, .cons huv q => Classical.choose (hadj huv) :: walkToWordAux G M' hadj q

theorem colorGraphOfPieces_isForest :
    (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).IsForest := by
  let G := colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
  have hadj_letter : ∀ {u v : X}, G.toSimpleGraph.Adj u v →
      ∃ ℓ : ι × Bool, ∃ hu : u ∈ (stepMap M ℓ).dom.1, ((stepMap M ℓ).equiv ⟨u, hu⟩).1 = v := by
    rintro u v ⟨c, hc, rfl⟩
    obtain ⟨p, rfl, hdom | hrng⟩ :=
      (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c u).mp hc
    · refine ⟨((pieces p).idx, false), (pieces p).sub_dom hdom, ?_⟩
      exact (colorGraphOfPieces_turn_dom side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hdom).symm
    · refine ⟨((pieces p).idx, true), (pieces p).rng_sub hrng, ?_⟩
      exact (colorGraphOfPieces_turn_rng side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same p hrng).symm
  have hwalk_eval : ∀ {a b : X} (q : G.toSimpleGraph.Walk a b),
      ∃ ha : a ∈ (wordMap M (walkToWordAux G M hadj_letter q)).dom.1,
        ((wordMap M (walkToWordAux G M hadj_letter q)).equiv ⟨a, ha⟩).1 = b := by
    intro a b q
    induction q with
    | nil => exact ⟨trivial, rfl⟩
    | @cons u v z huv qrest ih =>
      obtain ⟨hv, hveq⟩ := ih
      obtain ⟨hu, hueq⟩ := Classical.choose_spec (hadj_letter huv)
      have hdom : u ∈ (wordMap M (walkToWordAux G M hadj_letter (.cons huv qrest))).dom.1 :=
        (ClopenPartialMap.mem_trans_dom (stepMap M _) (wordMap M (walkToWordAux G M hadj_letter qrest)) u).mpr
          ⟨hu, hueq.symm ▸ hv⟩
      refine ⟨hdom, ?_⟩
      change ((wordMap M (walkToWordAux G M hadj_letter qrest)).equiv
        ⟨((stepMap M _).equiv ⟨u, hu⟩).1, ((ClopenPartialMap.mem_trans_dom _ _ _).mp hdom).2⟩).1 = z
      have hsub : (⟨((stepMap M _).equiv ⟨u, hu⟩).1, ((ClopenPartialMap.mem_trans_dom _ _ _).mp hdom).2⟩ :
          (wordMap M (walkToWordAux G M hadj_letter qrest)).dom.1) = ⟨v, hv⟩ := Subtype.ext hueq
      rw [hsub]; exact hveq
  have hwalk_red : ∀ {a b : X} (q : G.toSimpleGraph.Walk a b),
      q.IsTrail → IsReduced (walkToWordAux G M hadj_letter q) := by
    intro a b q
    induction q with
    | nil => intro _; trivial
    | @cons u v z huv qrest ih =>
      intro htr
      cases qrest with
      | nil => trivial
      | @cons _ w _ hvw qtail =>
        refine ⟨?_, ih htr.of_cons⟩
        intro hinv
        let ℓ₁ := Classical.choose (hadj_letter huv)
        let ℓ₂ := Classical.choose (hadj_letter hvw)
        obtain ⟨hu, hueq⟩ := Classical.choose_spec (hadj_letter huv)
        obtain ⟨hv, hveq⟩ := Classical.choose_spec (hadj_letter hvw)
        have hw_eq_u : w = u := by
          obtain ⟨hv', hv'eq⟩ := stepMap_inv_apply M ℓ₁ hu
          have hsub : ℓ₂ = invLetter ℓ₁ := hinv
          rw [← hveq]
          have hv2 : v ∈ (stepMap M (invLetter ℓ₁)).dom.1 := hsub ▸ hv
          have hcast : ∀ (a b : ι × Bool), a = b →
              ∀ (h1 : v ∈ (stepMap M a).dom.1) (h2 : v ∈ (stepMap M b).dom.1),
                ((stepMap M a).equiv ⟨v, h1⟩).1 = ((stepMap M b).equiv ⟨v, h2⟩).1 := by
            rintro _ _ rfl _ _; rfl
          rw [hcast ℓ₂ (invLetter ℓ₁) hsub hv hv2]
          have hsub2 : (⟨v, hv2⟩ : (stepMap M (invLetter ℓ₁)).dom.1) = ⟨_, hv'⟩ :=
            Subtype.ext hueq.symm
          rw [hsub2]; exact hv'eq
        have hnd := htr.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inl (by subst hw_eq_u; exact Sym2.eq_swap))
  intro x p hp
  have hne : walkToWordAux G M hadj_letter p ≠ [] := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ _ => simp [walkToWordAux]
  obtain ⟨hx, hxeq⟩ := hwalk_eval p
  exact hFor (walkToWordAux G M hadj_letter p) hne (hwalk_red p hp.isTrail) x hx hxeq

theorem colorGraphOfPieces_regular
    (hdeg0 : ∀ x, side x = false → (Finset.univ.filter fun p : PIdx => x ∈ (pieces p).dom.1).card = d)
    (hdeg1 : ∀ x, side x = true → (Finset.univ.filter fun p : PIdx => x ∈ (pieces p).rng.1).card = d) :
    (colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same).Regular d := by
  let G := colorGraphOfPieces side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
  intro x
  cases hs : side x with
  | false =>
    refine (Finset.card_bij (fun c hc => Classical.choose
        ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c x).mp
          (Finset.mem_filter.mp hc).2))
      (fun c hc => by
        have hsp := Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c x).mp
            (Finset.mem_filter.mp hc).2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2.resolve_right fun hr => ?_⟩
        have h1 := hM1 _ ((pieces _).rng_sub hr)
        simp [hs] at h1)
      (fun c₁ hc₁ c₂ hc₂ hEq => by
        have h1 := (Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c₁ x).mp
            (Finset.mem_filter.mp hc₁).2)).1
        have h2 := (Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c₂ x).mp
            (Finset.mem_filter.mp hc₂).2)).1
        rw [← h1, hEq, h2])
      (fun p hp => by
        have hxp : x ∈ (pieces p).dom.1 := (Finset.mem_filter.mp hp).2
        have hact : x ∈ G.active (pieces p).col :=
          (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
            (pieces p).col x).mpr ⟨p, rfl, Or.inl hxp⟩
        refine ⟨(pieces p).col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩, ?_⟩
        have hsp := Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
            (pieces p).col x).mp hact)
        have hdom' : x ∈ (pieces (Classical.choose _)).dom.1 :=
          hsp.2.resolve_right fun hr => by have h1 := hM1 _ ((pieces _).rng_sub hr); simp [hs] at h1
        by_contra hne
        exact Set.disjoint_left.mp (hdisj_dom _ p hne hsp.1) hdom' hxp)).trans (hdeg0 x hs)
  | true =>
    refine (Finset.card_bij (fun c hc => Classical.choose
        ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c x).mp
          (Finset.mem_filter.mp hc).2))
      (fun c hc => by
        have hsp := Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c x).mp
            (Finset.mem_filter.mp hc).2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2.resolve_left fun hd => ?_⟩
        have h1 := hM0 _ ((pieces _).sub_dom hd)
        simp [hs] at h1)
      (fun c₁ hc₁ c₂ hc₂ hEq => by
        have h1 := (Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c₁ x).mp
            (Finset.mem_filter.mp hc₁).2)).1
        have h2 := (Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same c₂ x).mp
            (Finset.mem_filter.mp hc₂).2)).1
        rw [← h1, hEq, h2])
      (fun p hp => by
        have hxp : x ∈ (pieces p).rng.1 := (Finset.mem_filter.mp hp).2
        have hact : x ∈ G.active (pieces p).col :=
          (colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
            (pieces p).col x).mpr ⟨p, rfl, Or.inr hxp⟩
        refine ⟨(pieces p).col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩, ?_⟩
        have hsp := Classical.choose_spec
          ((colorGraphOfPieces_active_iff side side_lc M hFor hM0 hM1 pieces hdisj_dom hdisj_rng hdisj_same
            (pieces p).col x).mp hact)
        have hrng' : x ∈ (pieces (Classical.choose _)).rng.1 :=
          hsp.2.resolve_left fun hd => by have h1 := hM0 _ ((pieces _).sub_dom hd); simp [hs] at h1
        by_contra hne
        exact Set.disjoint_left.mp (hdisj_rng _ p hne hsp.1) hrng' hxp)).trans (hdeg1 x hs)


end ColorGraphOfPiecesProps
end Assembly
end Paper3
