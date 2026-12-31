import Paper7.RecurrentExterior
import Paper7.RecurrentGameBase

/-! # Paper 7 §6.1. Legality of the simultaneous interior views

Seen from any interior endpoint, every exterior observation by time t
has already been made from its own exterior endpoint strictly before t.
Thus all tests transfer, including tests on edges crossing the boundary.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game
variable {n : ℕ} {V : Finset Γ} {x z : Raw}

namespace Exterior

theorem local_at (g v : Γ) (i : ℕ) :
    Local n (translate x g) v i ↔ Local n x (g*v) i := by
  simp only [Local,Rule.target,translate,← mul_assoc]

theorem link_at (g v : Γ) (a : Slot) :
    Link n (translate x g) v a ↔ Link n x (g*v) a := by
  simp only [Link,translate,← mul_assoc]

theorem in_star (h : Interior n V z) (e : ∀ v ∈ V, ∀ i, x (v,i) = z (v,i))
    {v : Γ} (hv : v ∈ V) (i : ℕ) : Local n x v i := by
  rw [Local,e v hv i]
  refine ⟨h.sizes v hv i,h.valid v hv i,h.sep v hv i,?_⟩
  intro pos inc q hq
  obtain ⟨m,eq⟩ := h.landing v hv i pos inc q hq
  exact (e _ m _).trans eq

theorem to_inner (b : Boundary V) {v : Γ} {a : Slot} (hv : b.outer v)
    (hout : ¬b.outer (v * edge a)) : v * edge a = b.base ∧ rev a = b.slot := by
  have back : b.outer (v * edge a * edge (rev a)) := by simpa [edge_rev] using hv
  exact b.exit (not_not.mp ((b.opposite _).not.mp hout)) back

def Previous (n : ℕ) (V : Finset Γ) (x z : Raw) (t : ℕ) :=
  ∀ r < t, ∀ b : Boundary V, Good n (rev b.slot) (rev b.slot ∈ (z (b.base,level n b.slot)).inc)
    (b.slot ∈ (z (b.base,level n b.slot)).out) (translate x b.tip) r

variable {t : ℕ} (c : Connected V) (h : Interior n V z)
    (e : ∀ v ∈ V, ∀ i, x (v,i) = z (v,i)) (prev : Previous n V x z t)
include c prev

omit prev in
theorem earlier {u v : Γ} (hu : u ∈ V) {b : Boundary V} (hv : b.outer v) {i : ℕ}
    (time : reveal n (u⁻¹ * v) i ≤ t) : reveal n (b.tip⁻¹ * v) i < t := by
  exact (Nat.add_lt_add_right (b.earlier n (b.covers c hu) hv) _).trans_le time

theorem tip_status {u : Γ} (hu : u ∈ V) (b : Boundary V)
    (time : reveal n (u⁻¹ * b.tip) (level n b.slot) ≤ t) :
    (rev b.slot ∈ (x (b.tip,level n b.slot)).out ↔ rev b.slot ∈ (z (b.base,level n b.slot)).inc) ∧
    (b.slot ∈ (x (b.tip,level n b.slot)).inc ↔ b.slot ∈ (z (b.base,level n b.slot)).out) := by
  have lt := earlier c hu b.outer_tip time
  rw [inv_mul_cancel] at lt
  have a := (prev _ lt b).status (by rw [rev_level])
  simpa only [Status,rev_level,rev_invol _,translate,mul_one] using a

include h e

theorem visible_star {u v : Γ} (hu : u ∈ V) (i : ℕ) (time : reveal n (u⁻¹ * v) i ≤ t) :
    Local n x v i := by
  by_cases hv : v ∈ V
  · exact in_star h e hv i
  obtain ⟨b,hb⟩ := Boundary.exists_outer c hv
  have lt := earlier c hu hb time
  have a := (prev _ lt b).stars _ hb i le_rfl
  rwa [local_at,mul_inv_cancel_left] at a

theorem visible_link {u v : Γ} (hu : u ∈ V) (a : Slot)
    (tv : reveal n (u⁻¹ * v) (level n a) ≤ t)
    (tw : reveal n (u⁻¹ * (v * edge a)) (level n a) ≤ t) :
    Link n x v a := by
  by_cases hv : v ∈ V
  · by_cases hw : v * edge a ∈ V
    · rw [Link,e _ hv,e _ hw]
      exact h.linked _ hv _ hw
    let b : Boundary V := ⟨(v,a),hv,hw⟩
    rw [Link,e _ hv]
    exact (tip_status c prev hu b tw).2.symm
  obtain ⟨b,hb⟩ := Boundary.exists_outer c hv
  by_cases hw : b.outer (v * edge a)
  · have lt := max_lt (earlier c hu hb tv) (earlier c hu hw tw)
    have he : Away (rev b.slot) (b.tip⁻¹ * v * edge a) := by rw [mul_assoc];exact hw
    have a' := (prev _ lt b).edges _ hb a he (le_max_left _ _) (by
      rw [mul_assoc]
      exact le_max_right _ _)
    rwa [link_at,mul_inv_cancel_left] at a'
  · obtain ⟨eq,ea⟩ := to_inner b hb hw
    have tip : b.tip = v := by rw [Boundary.tip,← eq,← ea,edge_rev,mul_inv_cancel_right]
    have ts := (tip_status c prev hu b (by rw [tip,← ea,rev_level];exact tv)).1
    rw [tip,← ea,rev_invol a,rev_level] at ts
    rw [Link,eq,e _ b.base_mem]
    exact ts

end Exterior

theorem inside_good (c : Connected V) (h : Interior n V z)
    (e : ∀ v ∈ V, ∀ i, x (v,i) = z (v,i)) (t : ℕ)
    (prev : ∀ r < t, ∀ b : Boundary V, Good n (rev b.slot)
      (rev b.slot ∈ (z (b.base,level n b.slot)).inc)
      (b.slot ∈ (z (b.base,level n b.slot)).out) (translate x b.tip) r)
    (b : Boundary V) : Good n b.slot (b.slot ∈ (z (b.base,level n b.slot)).out)
      (rev b.slot ∈ (z (b.base,level n b.slot)).inc) (translate x b.base) t := by
  constructor
  · intro _
    simp only [Status,translate,mul_one,e b.base b.base_mem,iff_self,and_self]
  · intro v _ i time
    rw [Exterior.local_at]
    exact Exterior.visible_star c h e prev b.base_mem i (by rw [inv_mul_cancel_left];exact time)
  · intro v _ a _ tv tw
    rw [Exterior.link_at]
    apply Exterior.visible_link c h e prev b.base_mem
    · rwa [inv_mul_cancel_left]
    · rwa [mul_assoc,inv_mul_cancel_left]

end Paper7.Recurrent.Game