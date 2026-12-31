import Paper7.OrderRays
import Paper7.AutoRayMap

/-!
# Paper 7, §10.1. Alternately orienting the finite site traversals

We keep coordinates for each finite list in both directions. The odd sites
start at the last entry of their original traversal and finish at the site.
-/

noncomputable section
open Classical Function Set
namespace Paper7.Ordering
open Pairing Cells Auto Auto.RayMap

variable {X I : Type} [MeasurableSpace X] {R : X → X → Prop} {r : ℕ}

namespace Sites
variable [Fintype I] (A : Sites I X R r) (hs : ∀ x, ¬ A.tall x)

abbrev SiteRays := Lists.Rays (fun u v : A.root => Steps R r u.val v.val)

omit [Fintype I] in
theorem site_rays [StandardBorelSpace X] : Nonempty A.SiteRays := by
  have := A.roots.standardBorel
  let f : A.root → A.root := fun u => ⟨A.next u.val,A.maps u.property⟩
  have hm : Measurable f := (A.regular.comp measurable_subtypeVal).subtype_mk
  have hi : Injective f := fun u v h =>
    Subtype.ext (A.inj u.property v.property (congrArg Subtype.val h))
  apply Lists.from_finite_past hm hi (fun u => A.bound _ u.property)
  intro u
  refine ⟨A.height u.val,?_⟩
  rintro ⟨v,hv⟩
  have aux (j : ℕ) : j ≤ A.height (f^[j] v).val := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [iterate_succ_apply']
      exact Nat.lt_of_le_of_lt ih (A.rise _ (f^[j] v).property)
  have h := aux (A.height u.val + 1)
  rw [hv] at h
  omega

variable (q : A.SiteRays)

def site (x : X) : A.root := ⟨A.top x,A.top_root x⟩

def len (u : A.root) := (A.line hs u.val).length

theorem len_pos (u) : 0 < A.len hs u := by
  obtain ⟨l,h⟩ := List.head?_eq_some_iff.mp (A.spec hs u.val).2.start
  simp [len,h]

def flipAt (u : A.root) (i : ℕ) := if q.height u % 2 = 0 then i else A.len hs u - 1 - i

theorem flip_lt {u i} (h : i < A.len hs u) : A.flipAt hs q u i < A.len hs u := by
  unfold flipAt
  split <;> omega

theorem flip_flip {u i} (h : i < A.len hs u) : A.flipAt hs q u (A.flipAt hs q u i) = i := by
  unfold flipAt
  split_ifs <;> omega

def ord (x) := A.flipAt hs q (A.site x) (A.pos hs x)

def vertex (u : A.root) (i) := read A.g u.val ((A.line hs u.val).getD i [])

def pick (u : A.root) (i) := A.vertex hs u (A.flipAt hs q u i)

theorem ord_lt (x) : A.ord hs q x < A.len hs (A.site x) :=
  A.flip_lt hs q (A.pos_lt hs x)

theorem pick_self (x) : A.pick hs q (A.site x) (A.ord hs q x) = x := by
  have h : A.pos hs x < A.len hs (A.site x) := A.pos_lt hs x
  rw [pick,ord,A.flip_flip hs q h,vertex,List.getD_eq_getElem _ _ h]
  simp only [site,A.entry hs x]
  exact A.route_read _ _

theorem picked {u i} (h : i < A.len hs u) :
    A.site (A.pick hs q u i) = u ∧ A.ord hs q (A.pick hs q u i) = i := by
  have ht := A.flip_lt hs q h
  let w := (A.line hs u.val).getD (A.flipAt hs q u i) []
  have hm : w ∈ A.line hs u.val := by
    unfold w
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem _
  obtain ⟨hy,hw⟩ := A.recover _ u.property w ((A.mem_line hs).mp hm)
  have he : A.site (A.pick hs q u i) = u := Subtype.ext hy
  refine ⟨he,?_⟩
  have hp : A.pos hs (A.pick hs q u i) = A.flipAt hs q u i := by
    change (A.line hs (A.top (read A.g u.val w))).idxOf (A.word (read A.g u.val w)) = _
    rw [hy,hw]
    unfold w
    rw [List.getD_eq_getElem _ _ ht]
    exact (A.spec hs _).2.unique.idxOf_getElem _ _
  rw [ord,he,hp,A.flip_flip hs q h]

theorem site_borel : Measurable A.site := A.top_borel.subtype_mk

theorem site_lines {t : X → A.root} (ht : Measurable t) :
    BorelChoice (fun x => A.line hs (t x).val) :=
  ((A.pool_borel hs).pre (measurable_subtypeVal.comp ht)).comp arrange

theorem orient_borel {t : X → A.root} (ht : Measurable t) {i : X → ℕ} (hi : BorelChoice i) :
    BorelChoice (fun x => A.flipAt hs q (t x) (i x)) := by
  have hh : BorelChoice (fun x => q.height (t x)) :=
    fun j => (q.measurable_height.comp ht) (MeasurableSet.singleton j)
  exact ((hh.prod (A.site_lines hs ht)).prod hi).comp
    (fun p => if p.1.1 % 2 = 0 then p.2 else p.1.2.length-1-p.2)

theorem ord_borel : BorelChoice (A.ord hs q) :=
  A.orient_borel hs q A.site_borel
    (((A.site_lines hs A.site_borel).prod A.words).comp (fun p => p.1.idxOf p.2))

theorem pick_borel {t : X → A.root} (ht : Measurable t) {i : X → ℕ} (hi : BorelChoice i) :
    Measurable (fun x => A.pick hs q (t x) (i x)) :=
  measurable_switch (((A.site_lines hs ht).prod (A.orient_borel hs q ht hi)).comp
    (fun p => p.1.getD p.2 [])) (fun w x => read A.g (t x).val w)
    (fun w => (read_measurable _ A.inverse w).comp (measurable_subtypeVal.comp ht))

end Sites
end Paper7.Ordering
