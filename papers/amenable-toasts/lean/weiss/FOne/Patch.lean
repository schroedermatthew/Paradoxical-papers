import FOne.Global
import FOne.PatchUpdate

/-! # Parallel finite-cell update

Read each local solution at the selected indices of its center fiber.
Coefficients across fibers are copied from the old field. The boundary
condition fixes both angles on such edges, so the exterior sums computed
before the update still give the exact global cost afterwards.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

universe u v

namespace FOne
namespace Patch.Labels

variable {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [MulAction G X]
    {S F : Finset G} {z : X → X} {n m b : ℕ} {P s : ℝ}
    {A : X → Tests m} {U R : X → Vec m} {a : X → X → Vec m}
    (t : Labels F z) {o : X → Update ↥F m}

def newU (o : X → Update ↥F m) (x : X) : Vec m := (o (z x)).u (t.tag x)
def newR (o : X → Update ↥F m) (x : X) : Vec m := (o (z x)).r (t.tag x)

def newA (a : X → X → Vec m) (o : X → Update ↥F m) (x y : X) : Vec m :=
  if z x = z y then (o (z x)).a (t.tag x) (t.tag y) else a x y

theorem newU_at (o : X → Update ↥F m) {w : X} {i : ↥F} (hi : t.active w i) :
    t.newU o (point w i) = (o w).u i := by
  rw [newU, t.at_center hi, show t.tag (point w i) = i from hi]

theorem newR_at (o : X → Update ↥F m) {w : X} {i : ↥F} (hi : t.active w i) :
    t.newR o (point w i) = (o w).r i := by
  rw [newR, t.at_center hi, show t.tag (point w i) = i from hi]

theorem newA_at (a : X → X → Vec m) (o : X → Update ↥F m)
    {w : X} {i j : ↥F} (hi : t.active w i) (hj : t.active w j) :
    t.newA a o (point w i) (point w j) = (o w).a i j := by
  rw [newA, t.at_center hi, t.at_center hj, if_pos rfl,
    show t.tag (point w i) = i from hi, show t.tag (point w j) = j from hj]

theorem new_field [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (hz : Measurable z)
    (hfield : Field S U R a) (ho : FinObs o)
    (hv : ∀ w, t.valid n P b s S A U R a w (o w)) :
    Field S (t.newU o) (t.newR o) (t.newA a o) := by
  have hc := obs_pre ho hz
  constructor
  · intro x y k
    by_cases he : z x = z y
    · rw [newA, newA, if_pos he, if_pos he.symm, he]
      exact (hv (z y)).skew _ _ _
    · rw [newA, newA, if_neg he, if_neg (Ne.symm he)]
      exact hfield.skew _ _ _
  · intro x
    exact (hv (z x)).box (t.tag x)
  · unfold newU
    exact obs_app (obs_map Update.u hc) t.obs
  · unfold newR
    exact obs_app (obs_map Update.r hc) t.obs
  · intro g hg
    exact obs_ite (measurableSet_eq_fun hz (hz.comp (hm g)))
      (obs_app (obs_app (obs_map Update.a hc) t.obs) (obs_pre t.obs (hm g)))
      (hfield.ma g hg)

theorem fixed_border (hv : ∀ w, t.valid n P b s S A U R a w (o w)) :
    ∀ x, border S z x → t.newU o x = U x := by
  intro x hx
  have h := (hv (z x)).fixed (t.tag x)
  rw [t.at_tag] at h
  exact h hx

/-- At an active index the new global cost is exactly the local output cost.
The exterior part here is still expressed in terms of the input field. -/
theorem new_cost (hs : SymmMoves S) (hv : ∀ w, t.valid n P b s S A U R a w (o w))
    {w : X} {i : ↥F} (hi : t.active w i) :
    total n P S A (t.newU o) (t.newR o) (t.newA a o) (point w i) =
      cost n P (t.neighbors S w) (fun j => exterior S z P U a (point w j))
        (fun j => A (point w j)) (o w).u (o w).r (o w).a i := by
  have hext : exterior S z P (t.newU o) (t.newA a o) = exterior S z P U a :=
    exterior_eq hs P (t.fixed_border hv) (fun _ _ h => if_neg h)
  rw [total_split n P S z, hext]
  symm
  have h := cost_image n P (t.neighbors S w) (point w) (exterior S z P U a) A
    (t.newU o) (t.newR o) (t.newA a o) (o w).u (o w).r (o w).a i (t.neighbor_inj S w i)
    (t.newU_at o hi).symm (t.newR_at o hi).symm
    (fun _ hj => (t.newU_at o (t.neighbor_active hi hj)).symm)
    (fun _ hj => (t.newA_at a o hi (t.neighbor_active hi hj)).symm)
  exact h.trans (cost_congr n P _ _ _ _ _ _ (t.image_eq hs hi))

theorem estimate (hs : SymmMoves S) (hv : ∀ w, t.valid n P b s S A U R a w (o w)) (x : X) :
    total n P S A (t.newU o) (t.newR o) (t.newA a o) x ≤
      max (total n P S A U R a x) (trigger P m) - s * levy b (border S z x) + s / 4 := by
  have hi := t.tag_active x
  have h := (hv (z x)).bound (t.tag x)
  rw [← t.new_cost hs hv hi, (t.old_cost hs n P A U R a (z x) (t.tag x)).2 hi,
    t.at_tag] at h
  exact h

end Patch.Labels

/-- Simultaneous cell updates for any measurable center map with finite displacements. -/
theorem patch {G : Type u} {X : Type v} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] {n m b : ℕ} {P : ℝ}
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G) (hs : SymmMoves S)
    (hd : (S.card : ℝ) ≤ Real.exp P)
    (hc : CellStep.{u} n m P b)
    (A : X → Tests m) (hA : ∀ i b, MeasurableSet {x | A x i b})
    (z : X → X) (hz : Measurable z) (F : Finset G) (hf : ∀ x, Adj F x (z x))
    (U R : X → Vec m) (a : X → X → Vec m) (hfield : FOne.Field S U R a)
    (hcost : ∀ x, total n P S A U R a x ≤ P * m) (s : ℝ) (hpos : 0 < s)
    (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P)) :
    ∃ (U' R' : X → Vec m) (a' : X → X → Vec m), FOne.Field S U' R' a' ∧
      ∀ x, total n P S A U' R' a' x ≤
        max (total n P S A U R a x) (trigger P m) - s * levy b (border S z x) + s / 4 := by
  obtain ⟨t⟩ := Patch.exists_labels hm hz hf
  obtain ⟨o, ho, hv⟩ := t.local_updates hm hs hd hc hA hz hfield hcost hpos hsize
  exact ⟨t.newU o, t.newR o, t.newA a o, t.new_field hm hz hfield ho hv, t.estimate hs hv⟩

end FOne
