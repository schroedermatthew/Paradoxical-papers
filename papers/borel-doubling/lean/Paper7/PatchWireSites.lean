import Paper7.PatchWireSwap

/-!
# Paper 7, §11. Simultaneously separated translates of an open patch

The tagged packing excludes finite orbits. Inside a single infinite orbit,
choose addresses for the given finite pattern, then reserve extra slots away
from every possible old or new target. Hausdorff separation persists on
one common open neighborhood of the base point.
-/

noncomputable section
open Function Set Classical Filter Topology

namespace Paper7.Patch

variable {G Y : Type} [Group G] [MulAction G Y]

/-- Restricting the packing to a finite orbit would decrease its cardinality. -/
theorem infinite_orbit {n : ℕ} {l : Code G Y (n+1) n} (hi : Injective (dispatch l))
    (p : Y) : (range fun g : G => g • p).Infinite := by
  let O := range fun g : G => g • p
  intro h
  let : Fintype O := h.fintype
  let : Nonempty O := ⟨⟨p,1,one_smul G p⟩⟩
  let a : O × Fin (n+1) → Y × Fin (n+1) := fun z => (z.1.val,z.2)
  have mem (z) : (dispatch l (a z)).1 ∈ O := by
    obtain ⟨g,hg⟩ := z.1.property
    change g • p = z.1.val at hg
    exact ⟨(l (a z)).1 * g,by simp only [mul_smul,hg]; rfl⟩
  let f : O × Fin (n+1) → O × Fin n :=
    fun z => (⟨(dispatch l (a z)).1,mem z⟩,(dispatch l (a z)).2)
  have hf : Injective f := by
    intro x y e
    have he : a x = a y := hi (congrArg (fun z : O × Fin n => (z.1.val,z.2)) e)
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext hx) hy
  have le := Fintype.card_le_of_injective f hf
  have pos := Fintype.card_pos (α := O)
  simp only [Fintype.card_prod,Fintype.card_fin,mul_add,mul_one] at le
  omega

/-- Pick countably many distinct addresses outside a prescribed finite set. -/
theorem addresses (I : Type) [Countable I] {p : Y}
    (ho : (range fun g : G => g • p).Infinite) (B : Finset G) :
    ∃ s : I → G, Injective (fun i => s i • p) ∧
      ∀ i, ∀ g ∈ B, s i • p ≠ g • p := by
  let Z := (range fun g : G => g • p) \ ((B : Set G).image fun g => g • p)
  let : Infinite Z := (ho.sdiff (B.finite_toSet.image (fun g => g • p))).to_subtype
  obtain ⟨r,hr⟩ := Countable.exists_injective_nat I
  let f : I → Z := Infinite.natEmbedding Z ∘ r
  have hf : Injective f := (Infinite.natEmbedding Z).injective.comp hr
  have h (i) : ∃ g : G, g • p = (f i).val := (f i).property.1
  choose s hs using h
  refine ⟨s,?_,?_⟩
  · intro i j he
    exact hf (Subtype.ext (((hs i).symm.trans he).trans (hs j)))
  · intro i g hg e
    exact (f i).property.2 ⟨g,hg,e.symm.trans (hs i)⟩

variable [TopologicalSpace Y] [T2Space Y] [ContinuousConstSMul G Y]

/-- If two translates of the shrunken patch meet, their centers agree. -/
theorem separate (p : Y) (T : Finset G) :
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
      ∀ g ∈ T, ∀ h ∈ T, ∀ x ∈ U, ∀ y ∈ U, g • x = h • y → g • p = h • p := by
  let V (g h : G) := {z : Y × Y | g • z.1 = h • z.2 → g • p = h • p}
  have hV (g h : G) : V g h ∈ 𝓝 (p,p) := by
    by_cases he : g • p = h • p
    · simp [V,he]
    have hn : IsOpen {z : Y × Y | g • z.1 ≠ h • z.2} :=
      isOpen_ne_fun (continuous_fst.const_smul _) (continuous_snd.const_smul _)
    exact mem_of_superset (hn.mem_nhds he) (fun _ hz e => (hz e).elim)
  have hm : (⋂ g ∈ T, ⋂ h ∈ T, V g h) ∈ 𝓝 (p,p) :=
    (biInter_mem T.finite_toSet).mpr fun g _ =>
      (biInter_mem T.finite_toSet).mpr fun h _ => hV g h
  obtain ⟨A,hA,B,hB,hp⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (inter_mem hA hB)
  refine ⟨U,op,mem,?_⟩
  intro g hg h hh x hx y hy
  have hz := hp (show (x,y) ∈ A ×ˢ B from ⟨(sub hx).1,(sub hy).2⟩)
  exact mem_iInter₂.mp (mem_iInter₂.mp hz g hg) h hh

/-- The reserved translates are pairwise disjoint and miss each of the
finitely many territories where a source slot might have its target. -/
theorem choose_patches [Countable G] (I : Type) [Fintype I] {p : Y}
    (ho : (range fun g : G => g • p).Infinite) (W F : Finset G) :
    ∃ (U : Set Y) (s : G → G) (d : I → G), IsOpen U ∧ U.Nonempty ∧
      (∀ g ∈ W, ∀ h ∈ W, ∀ x ∈ U, ∀ y ∈ U, s g • x = s h • y → g = h) ∧
      (∀ i j, ∀ x ∈ U, ∀ y ∈ U, d i • x = d j • y → i = j) ∧
      ∀ i, ∀ g ∈ W, ∀ k ∈ F, ∀ x ∈ U, ∀ y ∈ U, d i • x ≠ k • (s g • y) := by
  obtain ⟨s,hs,_⟩ := addresses G ho ∅
  let B := W.image s ∪ Finset.image₂ (· * ·) F (W.image s)
  obtain ⟨d,hd,avoid⟩ := addresses I ho B
  let T := B ∪ Finset.univ.image d
  obtain ⟨U,op,mem,sep⟩ := separate p T
  have sm (g) (hg : g ∈ W) : s g ∈ T :=
    Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hg))))
  have dm (i) : d i ∈ T :=
    Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨U,s,d,op,⟨p,mem⟩,?_,?_,?_⟩
  · intro g hg h hh x hx y hy e
    exact hs (sep _ (sm g hg) _ (sm h hh) x hx y hy e)
  · intro i j x hx y hy e
    exact hd (sep _ (dm i) _ (dm j) x hx y hy e)
  · intro i g hg k hk x hx y hy e
    have h : k * s g ∈ B := Finset.mem_union.mpr (.inr (Finset.mem_image₂.mpr
      ⟨k,hk,s g,Finset.mem_image_of_mem _ hg,rfl⟩))
    exact avoid i _ h (sep _ (dm i) _ (Finset.mem_union.mpr (.inl h)) x hx y hy
      (by rw [mul_smul]; exact e))

end Paper7.Patch
