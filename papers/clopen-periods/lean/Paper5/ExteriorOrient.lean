import Paper5.ExteriorDynamic
import Paper5.GroveFamily
import Paper5.GroveRegular

/-!
# The one-layer exterior forest (§13.3)

An edge joins a vertex to its translate by a selected positive
generator. The free Cayley graph supplies the leaf property.
The same choice of ends will be used for (8) and Lemma 7.
-/

noncomputable section
namespace Paper5.Exterior
open Classical Finset
open scoped Grove

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : ℕ} {d : Basis G k}

def site (v : G) : Grove.V G Unit := ⟨v,()⟩

omit [Group G] in
theorem site_inj : Function.Injective (site (G := G)) :=
  fun _ _ e => congrArg Grove.V.pos e

namespace Family
variable (F : Family d X)

def directed (x : X) (v w : Grove.V G Unit) : Prop :=
  ∃ i ∈ (F.data x).selected v.pos, w.pos = v.pos * d.pos i

theorem directed_clopen (v w : Grove.V G Unit) :
    IsClopen {x | F.directed x v w} := by
  have h := (F.lc_E v.pos).comp (fun A : Finset (Index k) => ∃ i ∈ A, w.pos = v.pos * d.pos i)
  simpa [Function.comp_def,directed] using h.isClopen_fiber True

theorem incidence {x v w} (h : F.directed x v w ∨ F.directed x w v) :
    ∃ p, w.pos = v.pos * d.step p := by
  rcases h with ⟨i,_,e⟩ | ⟨i,_,e⟩
  · exact ⟨(i,true),e⟩
  exact ⟨(i,false),by rw [e,d.step_false,mul_inv_cancel_right]⟩

def hypotheses : Grove.Hypotheses G X Unit where
  active x v := v.pos ∉ (F.data x).P
  edge := F.directed
  reps := univ.image fun i => (site (1 : G),site (d.pos i))
  cover := by
    rintro x v w ⟨i,_,e⟩
    refine ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,v.pos,?_⟩
    change (site (v.pos * 1),site (v.pos * d.pos i)) = (v,w)
    rw [mul_one,← e]
    rfl
  cl e _ := F.directed_clopen e.1 e.2
  eqv := by
    intro g x v w
    change (∃ i ∈ (F.data (g • x)).selected (g * v.pos),
      g * w.pos = g * v.pos * d.pos i) ↔ _
    simp only [F.shift_E,inv_mul_cancel_left,mul_assoc,mul_right_inj,directed]
  ends := by
    rintro x v w ⟨i,h,e⟩
    rw [e]
    exact (F.data x).endpoints h
  asymm := by
    rintro x v w ⟨i,_,e⟩ ⟨j,_,f⟩
    have t : d.step (i,true) = d.step (j,false) := by
      rw [d.step_true,d.step_false]
      apply mul_left_cancel (a := v.pos)
      rw [← e,f,mul_inv_cancel_right]
    exact (by decide : true ≠ false) (Prod.mk.inj (d.injective t)).2
  branching := by
    intro x v h
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp ((F.data x).enough _ h)
    exact ⟨site (v.pos*d.pos i),site (v.pos*d.pos j),⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,
      fun e => ne (Prod.mk.inj (d.injective (mul_left_cancel (site_inj e)))).1⟩
  leaf := by
    intro x U h
    obtain ⟨v,hv,unique⟩ := d.leaf _ (h.image Grove.V.pos)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    refine ⟨w,hw,fun a b ha hb ea eb => ?_⟩
    obtain ⟨p,hp⟩ := F.incidence ea
    obtain ⟨q,hq⟩ := F.incidence eb
    have t := unique p q (hp ▸ mem_image_of_mem Grove.V.pos ha)
      (hq ▸ mem_image_of_mem Grove.V.pos hb)
    change site a.pos = site b.pos
    rw [hp,hq,t]

/-- The neighborhood bound is the full list of Cayley neighbors.
It includes every selected edge in both directions. -/
def grove : Grove.Family G X Unit where
  edge := F.directed
  nbr v := d.S.image fun s => site (v.pos*s)
  bound := by
    intro x v w h
    obtain ⟨p,e⟩ := F.incidence h
    exact mem_image.mpr ⟨_,d.mem p,congrArg site e.symm⟩
  cl := F.directed_clopen
  eqv := F.hypotheses.eqv
  asymm := F.hypotheses.asymm
  enough h := F.hypotheses.branching (h.elim (fun e => (F.hypotheses.ends e).1)
    (fun e => (F.hypotheses.ends e).2))
  leaf_away := F.hypotheses.leaf_away

theorem active_iff (x : X) (v : G) : F.grove.active x (site v) ↔ v ∉ (F.data x).P := by
  constructor
  · rintro ⟨_,i,hi,_⟩
    exact ((F.data x).endpoints hi).1
  intro h
  obtain ⟨i,hi⟩ := ((F.data x).nonempty v).mpr h
  exact ⟨site (v*d.pos i),i,hi,rfl⟩

abbrev Omega := F.grove.Whole

def proj : C(F.Omega,X) := F.grove.stopProj.comp F.grove.includeWhole

theorem onto : Function.Surjective F.proj := F.grove.whole_at

instance [Nonempty X] : Nonempty F.Omega := ⟨(F.onto (Classical.arbitrary X)).choose⟩

end Family
end Paper5.Exterior
