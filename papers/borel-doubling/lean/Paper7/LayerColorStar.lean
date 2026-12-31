import Paper7.LayerColorData
import Paper7.TreeStar

/-! # Paper 7, §14.3. Measurable stars for the layered graph -/

noncomputable section
open Paper7.TreeGame (Star Opp)
open Paper7.Threshold

namespace Paper7.Layer.Coloring

variable {G : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    [MeasurableSpace (List (Fin (n+1)))]
    {j : Fin (n+1) → Cyclic n × G →* G} (c : Coloring j)

def star (v : Site j) : Star n where
  inc := Finset.univ.image (c.inc v)
  out := Finset.univ.image (c.out v)
  sizeIn := by
    rw [Finset.card_image_of_injective _ (c.inc_inj v),Finset.card_univ,
      Fintype.card_congr (@Multiplicative.toAdd (ZMod n)),ZMod.card]
  sizeOut := by
    rw [Finset.card_image_of_injective _ (c.out_inj v),Finset.card_univ,Fintype.card_fin]
  sep := by
    apply Finset.disjoint_left.mpr
    intro k hi ho
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp hi
    obtain ⟨i,_,f⟩ := Finset.mem_image.mp ho
    exact c.sep v b i (e.trans f.symm)

theorem mem_inc (v : Site j) (k : Palette n) :
    k ∈ (c.star v).inc ↔ ∃ b, c.inc v b = k := by simp [star]

theorem mem_out (v : Site j) (k : Palette n) :
    k ∈ (c.star v).out ↔ ∃ i, c.out v i = k := by simp [star]

theorem edge (v : Site j) (i : Fin (n+1)) :
    Opp (c.star v) (c.out v i) (c.star (child j v i)) := by
  obtain ⟨b,h,_⟩ := c.out_child v i
  exact .inl ⟨(c.mem_out _ _).mpr ⟨i,rfl⟩,(c.mem_inc _ _).mpr ⟨b,h⟩⟩

theorem measurable_star : Measurable c.star := by
  have h : MeasurableEmbedding (fun s : Star n => (s.inc,s.out)) :=
    (measurable_of_finite _).measurableEmbedding (by
      rintro ⟨a,b,_,_,_⟩ ⟨d,e,_,_,_⟩ h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl)
  apply h.measurable_comp_iff.mp
  have mi : Measurable c.inc := Measurable.of_eval c.minc
  have mo : Measurable c.out := Measurable.of_eval c.mout
  exact ((measurable_of_finite (fun l : Cyclic n → Palette n => Finset.univ.image l)).comp mi).prodMk
    ((measurable_of_finite (fun l : Fin (n+1) → Palette n => Finset.univ.image l)).comp mo)

end Paper7.Layer.Coloring
