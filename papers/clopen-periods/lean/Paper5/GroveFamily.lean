import Paper5.GroveCore

/-!
# From a finite list of edge orbits and the usual forest property to a family

A pair of vertices has at most one group element moving its first
endpoint to a specified vertex. Thus finitely many edge orbits give
a finite neighborhood bound. The ordinary finite-subforest leaf
condition suffices even when one vertex is forbidden as a leaf.
-/

noncomputable section
namespace Paper5.Grove
open Classical Finset
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
local notation "W" => V Γ L

/-- Data from §5.1. Activity and its regularity can also be recovered
from outgoing incidence. Clopenness need only be checked at the chosen
representatives. -/
structure Hypotheses (Γ X L : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] where
  active : X → V Γ L → Prop
  edge : X → V Γ L → V Γ L → Prop
  reps : Finset (Edge Γ L)
  cover : ∀ {x v w}, edge x v w → ∃ e ∈ reps, ∃ g : Γ, g • e = (v,w)
  cl : ∀ e ∈ reps, IsClopen {x | edge x e.1 e.2}
  eqv : ∀ (g : Γ) x v w, edge (g • x) (g • v) (g • w) ↔ edge x v w
  ends : ∀ {x v w}, edge x v w → active x v ∧ active x w
  asymm : ∀ {x v w}, edge x v w → ¬ edge x w v
  branching : ∀ {x v}, active x v → ∃ a b, edge x v a ∧ edge x v b ∧ a ≠ b
  leaf : ∀ x (U : Finset (V Γ L)), U.Nonempty →
    ∃ v ∈ U, ∀ a b, a ∈ U → b ∈ U →
      (edge x v a ∨ edge x a v) → (edge x v b ∨ edge x b v) → a = b

namespace Hypotheses
variable (H : Hypotheses Γ X L) {x : X} {v w : V Γ L}

def nbr (v : W) : Finset W :=
  (H.reps.image fun e => (v.pos * e.1.pos⁻¹) • e.2) ∪
  (H.reps.image fun e => (v.pos * e.2.pos⁻¹) • e.1)

theorem bound (h : H.edge x v w ∨ H.edge x w v) : w ∈ H.nbr v := by
  rcases h with h | h
  · obtain ⟨⟨a,b⟩,he,g,eq⟩ := H.cover h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (g • a,g • b) = (v,w) from eq)
    refine mem_union_left _ (mem_image.mpr ⟨(a,b),he,?_⟩)
    change (g*a.pos*a.pos⁻¹) • b = _
    rw [mul_inv_cancel_right]
  · obtain ⟨⟨a,b⟩,he,g,eq⟩ := H.cover h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (g • a,g • b) = (w,v) from eq)
    refine mem_union_right _ (mem_image.mpr ⟨(a,b),he,?_⟩)
    change (g*b.pos*b.pos⁻¹) • a = _
    rw [mul_inv_cancel_right]

theorem no_loop (h : H.edge x v w ∨ H.edge x w v) : v ≠ w := by
  rintro rfl
  have e := or_self_iff.mp h
  exact H.asymm e e

theorem leaf_away (x : X) (U : Finset W) (p : W) (h : ∃ v ∈ U, v ≠ p) :
    ∃ v ∈ U, v ≠ p ∧ ∀ a b, a ∈ U → b ∈ U →
      (H.edge x v a ∨ H.edge x a v) → (H.edge x v b ∨ H.edge x b v) → a = b := by
  induction U using Finset.strongInductionOn generalizing p with
  | _ U ih =>
    obtain ⟨u,hu,hn⟩ := h
    obtain ⟨v,hv,hl⟩ := H.leaf x U ⟨u,hu⟩
    by_cases e : v = p
    case neg => exact ⟨v,hv,e,hl⟩
    subst v
    by_cases t : ∃ w ∈ U.erase p, H.edge x p w ∨ H.edge x w p
    · obtain ⟨w,hw,had⟩ := t
      have hm := mem_erase.mp hw
      by_cases hh : ∃ y ∈ U.erase p, y ≠ w
      · obtain ⟨z,hz,hne,hz'⟩ := ih _ (erase_ssubset hv) w hh
        obtain ⟨hzp,hzu⟩ := mem_erase.mp hz
        have no : ¬ (H.edge x z p ∨ H.edge x p z) :=
          fun h => hne (hl z w hzu hm.2 h.symm had)
        refine ⟨z,hzu,hzp,fun a b ha hb hea heb => hz' a b ?_ ?_ hea heb⟩
        · exact mem_erase.mpr ⟨fun e => no (e ▸ hea),ha⟩
        · exact mem_erase.mpr ⟨fun e => no (e ▸ heb),hb⟩
      · have only (a) (ha : a ∈ U) (had : H.edge x w a ∨ H.edge x a w) : a = p :=
          by_contra fun ha' => hh ⟨a,mem_erase.mpr ⟨ha',ha⟩,(H.no_loop had).symm⟩
        exact ⟨w,hm.2,hm.1,fun a b ha hb hea heb => (only a ha hea).trans (only b hb heb).symm⟩
    · obtain ⟨z,hz,hz'⟩ := H.leaf x (U.erase p) ⟨u,mem_erase.mpr ⟨hn,hu⟩⟩
      have no : ¬ (H.edge x z p ∨ H.edge x p z) := fun h => t ⟨z,hz,h.symm⟩
      refine ⟨z,(mem_erase.mp hz).2,(mem_erase.mp hz).1,fun a b ha hb hea heb => hz' a b ?_ ?_ hea heb⟩
      · exact mem_erase.mpr ⟨fun e => no (e ▸ hea),ha⟩
      · exact mem_erase.mpr ⟨fun e => no (e ▸ heb),hb⟩

variable [ContinuousConstSMul Γ X]

theorem cl_edge (v w : W) : IsClopen {x | H.edge x v w} := by
  by_cases h : ∃ x, H.edge x v w
  · obtain ⟨x,hx⟩ := h
    obtain ⟨⟨a,b⟩,he,g,eq⟩ := H.cover hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (g • a,g • b) = (v,w) from eq)
    have e : {x | H.edge x (g • a) (g • b)} = (g⁻¹ • ·) ⁻¹' {x | H.edge x a b} := by
      ext y
      simpa using H.eqv g (g⁻¹ • y) a b
    rw [e]
    exact (H.cl (a,b) he).preimage (continuous_const_smul _)
  · push Not at h
    simp [h,isClopen_empty]

def family : Family Γ X L where
  edge := H.edge
  nbr := H.nbr
  bound := H.bound
  cl := H.cl_edge
  eqv := H.eqv
  asymm := H.asymm
  enough e := H.branching (e.elim (fun h => (H.ends h).1) (fun h => (H.ends h).2))
  leaf_away := H.leaf_away

theorem active_iff (x : X) (v : W) : H.family.active x v ↔ H.active x v := by
  constructor
  · rintro ⟨w,hw⟩
    exact (H.ends hw).1
  intro h
  obtain ⟨a,_,ha,_⟩ := H.branching h
  exact ⟨a,ha⟩

theorem edge_iff (x : X) (v w : W) : H.family.edge x v w ↔ H.edge x v w := Iff.rfl

end Hypotheses
end Paper5.Grove
