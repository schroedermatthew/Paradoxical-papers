import Paper9.TowerCompare

/-! §7.2 without (B). The integer discrepancy of a clopen test
can be corrected using only strict comparison. We keep one
specified representative of each class. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

structure Columns (G X : Type) [Group G] [MetricSpace X] [MulAction G X] where
  T : X → X → Prop
  t : GTower G T
  b : BaseMap G T

namespace Columns
variable (d : Columns G X)

def base := {x | d.b.r x = x}

noncomputable def score (A B : Set X) (x : X) : ℤ :=
  (qty d.T x A : ℤ) - qty d.T x B

noncomputable def height (x : X) := (fiber d.T x).ncard

lemma same {x y} : d.T x y ↔ d.b.r x = d.b.r y := by
  refine ⟨fun h => d.b.same h,?_⟩
  intro h
  have m := d.b.move x
  rw [h] at m
  exact d.t.tower.equiv.trans m (d.t.tower.equiv.symm (d.b.move y))

lemma root (x) : d.b.r x ∈ d.base := (d.b.same (d.b.move x)).symm

lemma cl : IsClopen d.base := by
  refine ⟨isClosed_eq d.b.cont continuous_id,isOpen_iff_mem_nhds.mpr ?_⟩
  exact fun _ hx => stable_eq d.t.tower d.b.cont continuous_id
    (fun z => d.t.tower.equiv.symm (d.b.move z)) hx

lemma unique (x : X) : fiber d.T x ∩ d.base = {d.b.r x} := by
  ext z
  exact ⟨fun h => (show d.b.r z = z from h.2).symm.trans (d.b.same h.1).symm,
    fun h => (show z = d.b.r x from h).symm ▸
      (show d.b.r x ∈ fiber d.T x ∩ d.base from ⟨d.b.move x,d.root x⟩)⟩

lemma base_qty (x) : qty d.T x d.base = 1 := by rw [qty,d.unique,ncard_singleton]

lemma score_same {x y} (h : d.T x y) : d.score A B x = d.score A B y := by
  simp only [score,qty,fiber_eq d.t.tower.equiv h]

lemma height_same {x y} (h : d.T x y) : d.height x = d.height y := by
  rw [height,height,fiber_eq d.t.tower.equiv h]

lemma score_qty (P : ℤ → Prop) (x : X) :
    qty d.T x (d.base ∩ {z | P (d.score A B z)}) = if P (d.score A B x) then 1 else 0 := by
  have s : Stable d.T {z | P (d.score A B z)} := fun _ _ h => by
    simp only [mem_ofPred_eq,d.score_same (A := A) (B := B) h]
  rw [cut_qty s,d.base_qty]
  rfl

variable [CompactSpace X] [TotallyDisconnectedSpace X]

lemma score_lc (a : IsClopen A) (b : IsClopen B) (x) :
    ∀ᶠ z in 𝓝 x, d.score A B z = d.score A B x := by
  filter_upwards [near_qty d.t.tower x a,near_qty d.t.tower x b] with z e f
  simp only [score,e,f]

lemma score_cl (a : IsClopen A) (b : IsClopen B) (P : ℤ → Prop) :
    IsClopen {z | P (d.score A B z)} := by
  apply clopen_of_near
  intro x
  filter_upwards [d.score_lc a b x] with z e
  simp only [e]

omit [TotallyDisconnectedSpace X] in
lemma score_bound (x : X) :
    -(d.height x : ℤ) ≤ d.score A B x ∧ d.score A B x ≤ d.height x := by
  have k (D : Set X) : qty d.T x D ≤ d.height x :=
    ncard_le_ncard inter_subset_left (fin d.t.tower x)
  unfold score
  have u := k A
  have v := k B
  omega

end Columns
end Paper9.Tower
