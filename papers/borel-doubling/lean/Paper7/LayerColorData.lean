import Paper7.LayerColorBase
import Paper7.LayerQuotient

/-! # Paper 7, §14.3. Endpoint agreement for tagged edge colors

The input list is indexed using the fixed representative at the
target. A different representative permutes that list. -/

noncomputable section
open Function Set Paper7.Threshold

namespace Paper7.Layer

variable {G : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    [MeasurableSpace (List (Fin (n+1)))]

structure Coloring (j : Fin (n+1) → Cyclic n × G →* G) where
  out : Site j → Fin (n+1) → Palette n
  inc : Site j → Cyclic n → Palette n
  mout : ∀ i, Measurable (fun v => out v i)
  minc : ∀ b, Measurable (fun v => inc v b)
  out_inj : ∀ v, Injective (out v)
  inc_inj : ∀ v, Injective (inc v)
  sep : ∀ v b i, inc v b ≠ out v i
  link : ∀ v i b, inc (child j v i) b = out (parent j (child j v i) b) i

namespace Coloring

variable {j : Fin (n+1) → Cyclic n × G →* G} (c : Coloring j)

theorem out_child (v : Site j) (i : Fin (n+1)) :
    ∃ b, c.inc (child j v i) b = c.out v i ∧ parent j (child j v i) b = v := by
  obtain ⟨b,h⟩ := exists_parent j v i
  exact ⟨b,by rw [c.link,h],h⟩

theorem inc_child (v : Site j) (i : Fin (n+1)) (b : Cyclic n) :
    c.inc (child j v i) b = c.out v i ↔ parent j (child j v i) b = v := by
  obtain ⟨a,e,h⟩ := c.out_child v i
  exact ⟨fun eq => by rw [c.inc_inj _ (eq.trans e.symm),h],fun he => by rw [c.link,he]⟩

theorem inc_site (w : List (Fin (n+1))) (i : Fin (n+1)) (x : free G) (b : Cyclic n) :
    c.inc (site j (w ++ [i]) x) b = c.out (parent j (site j (w ++ [i]) x) b) i := by
  rw [← child_site,c.link]

theorem ranges (w : List (Fin (n+1))) (i : Fin (n+1)) (x : free G) :
    range (c.inc (site j (w ++ [i]) x)) =
      range (fun b => c.out (site j w (arm j w i b • x)) i) := by
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    let y := arm j w i b • rep j (w ++ [i]) x
    have e : rep j (w ++ [i]) y = rep j (w ++ [i]) x := by
      unfold y
      rw [rep_invariant j _ _ (arm_mem j _ _ _),rep_rep]
    obtain ⟨a,h⟩ := (rep_snoc_fiber j w i x y).mp e
    refine ⟨a,?_⟩
    rw [c.inc_site,parent_site]
    exact congrArg (fun v => c.out v i) ((site_eq j _ _ _).mpr h).symm
  · rintro ⟨b,rfl⟩
    obtain ⟨a,h,_⟩ := c.out_child (site j w (arm j w i b • x)) i
    rw [child_site] at h
    have e : site j (w ++ [i]) (arm j w i b • x) = site j (w ++ [i]) x :=
      (site_eq j _ _ _).mpr (rep_invariant j _ _ (arm_mem j _ _ _) x)
    rw [e] at h
    exact ⟨a,h⟩

end Coloring
end Paper7.Layer
