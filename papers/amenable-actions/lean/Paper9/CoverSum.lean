import Paper9.CoverFinite

/-! Counting each underlying arrow once gives a continuous Reiter
family on the finite lists of bisections. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

variable [TopologicalSpace I] [DiscreteTopology I] [T2Space D]
  {F : Set D} {w : D → ℝ} {ε : ℝ} {T : Finset (E.Deck I)} {i : I}

def Lists (w : D → ℝ) (i : I) (T : Finset (E.Deck I)) : Prop :=
  ∀ y : Units X I, ∀ d, w d ≠ 0 → E.dst d = y.1.1 →
    ∃ s : T, E.valid i y s.val ∧ E.incoming y s.val = d

theorem normalized (hw : E.ReiterFunction F ε w) (h : E.Lists w i T)
    (y : Units X I) : ∑ t, (E.charts i T).weight w y t = 1 := by
  let L := E.charts i T
  obtain ⟨S,m,a⟩ := hw.mass y.1.1
  have e := L.total w y (fun _ => True)
  simp only [Atlas.wt,ite_true] at e
  rw [e,← a]
  apply le_antisymm
  · apply ChartList.compare w hw.nonneg
    intro d hd ne
    obtain ⟨t,_,_,rfl⟩ := L.mem.mp hd
    exact (m _).mpr ⟨E.dst_incoming _ _,ne⟩
  · apply ChartList.compare w hw.nonneg
    intro d hd ne
    obtain ⟨t,p,e⟩ := L.select (y := y) (a := d) (h y d ne ((m d).mp hd).1)
    exact L.mem.mpr ⟨t,trivial,p,e⟩

theorem translated (hw : E.ReiterFunction F ε w) (h : E.Lists w i T)
    (y : Units X I) (g : E.Deck I) (hg : E.label y.1 g.1 ∈ F) (P : T → Prop) :
    Atlas.wt ((E.charts i T).weight w y) P ≤
      Atlas.wt ((E.charts i T).weight w (g • y)) (fun t => ∃ s, P s ∧
        (E.book I).arrow (s.val⁻¹ • y) (g*s.val) =
          (E.book I).arrow (s.val⁻¹ • y) t.val) + ε := by
  let L := E.charts i T
  let a := E.label y.1 g.1
  have ends (d) (hd : d ∈ L.live y P) : E.dst d = E.src a := by
    obtain ⟨t,_,_,rfl⟩ := L.mem.mp hd
    exact (E.dst_incoming y t.val).trans (E.source _ _).symm
  rw [L.total,L.total]
  refine (hw.approx a hg _ ends).trans (add_le_add_left ?_ ε)
  apply ChartList.compare w hw.nonneg
  intro b hb ne
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
  have dst : E.dst (E.mul a d) = (g • y).1.1 :=
    (E.dst_mul (ends d hd).symm).trans (E.target _ _)
  obtain ⟨t,pt,et⟩ := L.select (y := g • y) (a := E.mul a d) (h _ _ ne dst)
  obtain ⟨s,ps,ks,rfl⟩ := L.mem.mp hd
  exact L.mem.mpr ⟨t,⟨s,ps,E.link i y g s.val t.val ks.1 pt.1 et⟩,pt,et⟩

end Paper9.Cut.Etale
