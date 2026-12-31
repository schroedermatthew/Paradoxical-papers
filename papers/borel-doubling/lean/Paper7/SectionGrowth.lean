import Paper7.GardenCount
import Paper7.GardenAttach

/-! # Paper 7, §13.2. Growth and distance at a common root

The identity supplies the edge games for a general section. For omissions
we use the given compression itself so that every interior point lies in
its image. The norm of the summable sequence permits any value at zero.
-/

noncomputable section
open Paper7.Growth Paper7.Threshold Paper7.Barrier
open Paper7.Arrays.Example (Γ)
open Function Set Classical Filter
namespace Paper7.TreeGame
open Garden

variable {n d : ℕ} {w : ℕ → ℝ}

theorem Garden.Estimate.mono {a v : ℕ → ℝ}
    (h : Estimate n v a) (hw : ∀ r, w r ≤ v r) : Estimate n w a := by
  obtain ⟨⟨c,hc,hv⟩,lim⟩ := h
  refine ⟨⟨c,hc,?_⟩,lim⟩
  filter_upwards [hv] with r hr
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw r) hc.le)
    (by positivity)) hr

theorem growth_joint (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (mv : ∀ x, ∃ g ∈ S, g • x = f x)
    {A : Set (X n)} (m : MeasurableSet A) (h : Barrier.Complete turn A)
    (hs : Summable w) :
    ∃ x, Estimate n w (counts A x) ∧ (A = (range f)ᶜ → ∃ B, RaysAt x h.dist B) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p,K,hp,hb,he,win⟩ := section_game_bound hn f hf hi S mv m h
  have hd (x) : 0 ≤ div p x := by rw [he]; split <;> omega
  obtain ⟨L,en⟩ := Plan.choose_plan hn K (fun r => norm_nonneg (w r)) hs.norm
  obtain ⟨P⟩ := coloring hn
  obtain ⟨T⟩ := orchard hn p hp hb hd (L.request P h.dist) (L.attach P p hd h.dist h.distance win)
  refine ⟨T.pt T.root,(L.result P h T en).mono (fun r => le_abs_self _),
    fun eq => ⟨K+2,simultaneous T h.dist h.distance ?_ K (L.near P h.dist)⟩⟩
  intro x hx
  apply Nat.pos_of_ne_zero
  intro h0
  have he0 := (h.zero x).mp h0
  rw [eq] at he0
  rw [he,ite_eq_right he0] at hx
  omega

theorem proposition3_tree (hn : 2 ≤ n) {A : Set (X n)} (m : MeasurableSet A)
    (h : Barrier.Complete turn A) (hs : Summable w) :
    ∃ x, Estimate n w (counts A x) := by
  obtain ⟨x,hx,_⟩ := growth_joint hn id measurable_id injective_id {1}
    (fun x => ⟨1,by simp,one_smul _ x⟩) m h hs
  exact ⟨x,hx⟩

theorem proposition3_omitted_tree (hn : 2 ≤ n) {F : X n → X n}
    (h : Within n d F) (hs : Summable w) :
    ∃ x, Estimate n w (counts (range F)ᶜ x) ∧
      ∃ B, RaysAt x (complete_of_hits (A := (range F)ᶜ) h.2.2.1).dist B := by
  obtain ⟨x,hx,rays⟩ := growth_joint hn F h.1 h.2.1 _ h.moves
    (omitted_measurable _ h.moves h.1) (complete_of_hits (A := (range F)ᶜ) h.2.2.1) hs
  exact ⟨x,hx,rays rfl⟩

end Paper7.TreeGame
