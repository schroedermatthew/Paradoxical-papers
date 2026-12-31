import Paper7.OrderSiteMap

/-!
# Paper 7, §10.1. Substituting finite lists in a two-sided orbit

The projection to sites and the map taking a site to its first entry both
preserve orbit membership. This transfers the transversal to the new map.
-/

noncomputable section
open Classical Function Set
namespace Paper7.Ordering
open Pairing Cells Auto Auto.RayMap

variable {X I : Type} [MeasurableSpace X] {R : X → X → Prop} {r : ℕ}

namespace Sites
variable [Fintype I] (A : Sites I X R r) (hs : ∀ x, ¬ A.tall x)

variable (q : A.SiteRays)

def walk (x) :=
  if A.ord hs q x + 1 < A.len hs (A.site x)
  then A.pick hs q (A.site x) (A.ord hs q x + 1)
  else A.pick hs q (RayMap.forward q (A.site x)) 0

def retreat (x) :=
  if A.ord hs q x = 0
  then A.pick hs q (backward q (A.site x)) (A.len hs (backward q (A.site x))-1)
  else A.pick hs q (A.site x) (A.ord hs q x - 1)

theorem retreat_walk (x) : A.retreat hs q (A.walk hs q x) = x := by
  unfold walk
  split
  · rename_i h
    obtain ⟨ht,hp⟩ := A.picked hs q h
    rw [retreat,hp,ite_eq_right (by omega),ht,Nat.add_sub_cancel,A.pick_self]
  · rename_i h
    have he := A.ord_lt hs q x
    obtain ⟨ht,hp⟩ := A.picked hs q (A.len_pos hs (RayMap.forward q (A.site x)))
    rw [retreat,hp,ite_eq_left rfl,ht,back_forward,
      show A.len hs (A.site x) - 1 = A.ord hs q x by omega,A.pick_self]

theorem walk_retreat (x) : A.walk hs q (A.retreat hs q x) = x := by
  have he := A.ord_lt hs q x
  unfold retreat
  split
  · rename_i h
    have hl := A.len_pos hs (backward q (A.site x))
    obtain ⟨ht,hp⟩ := A.picked hs q
      (show A.len hs (backward q (A.site x))-1 < A.len hs (backward q (A.site x)) by omega)
    rw [walk,hp,ht,ite_eq_right (by omega),forward_back,← h,A.pick_self]
  · rename_i h
    obtain ⟨ht,hp⟩ := A.picked hs q (show A.ord hs q x - 1 < A.len hs (A.site x) by omega)
    rw [walk,hp,ht,show A.ord hs q x - 1 + 1 = A.ord hs q x by omega,
      ite_eq_left he,A.pick_self]

variable [StandardBorelSpace X]

theorem walk_borel : Measurable (A.walk hs q) := by
  have := A.roots.standardBorel
  have h : MeasurableSet {x | A.ord hs q x + 1 < A.len hs (A.site x)} := by
    have hb := ((A.ord_borel hs q).prod (A.site_lines hs A.site_borel)).comp
      (fun p => decide (p.1+1 < p.2.length)) true
    simpa only [comp_apply,decide_eq_true_eq,len] using hb
  exact Measurable.ite h (A.pick_borel hs q A.site_borel ((A.ord_borel hs q).comp (·+1)))
    (A.pick_borel hs q ((auto q).measurable.comp A.site_borel)
      ((A.ord_borel hs q).comp (fun _ => 0)))

def inflate : X ≃ᵐ X where
  toFun := A.walk hs q
  invFun := A.retreat hs q
  left_inv := A.retreat_walk hs q
  right_inv := A.walk_retreat hs q
  measurable_toFun := A.walk_borel hs q
  measurable_invFun := by
    have hb := (A.walk_borel hs q).measurableEmbedding (LeftInverse.injective (A.retreat_walk hs q))
    apply hb.measurable_comp_iff.mp
    change Measurable (A.walk hs q ∘ A.retreat hs q)
    rw [show A.walk hs q ∘ A.retreat hs q = id from funext (A.walk_retreat hs q)]
    exact measurable_id

theorem inflate_infinite : InfiniteOrbits (A.inflate hs q) := by
  let key : X → ℤ ×ₗ ℕ := fun y => toLex (clock q (A.site y),A.ord hs q y)
  have rise (x) : key x < key (A.walk hs q x) := by
    unfold key walk
    split
    · rename_i h
      obtain ⟨ht,hp⟩ := A.picked hs q h
      rw [ht,hp]
      exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · obtain ⟨ht,_⟩ := A.picked hs q (A.len_pos hs (RayMap.forward q (A.site x)))
      rw [ht,tick]
      exact Prod.Lex.left _ _ (by omega)
  intro x
  have hm : StrictMono (fun n => key ((A.walk hs q)^[n] x)) :=
    strictMono_nat_of_lt_succ (fun n => by rw [iterate_succ_apply']; exact rise _)
  apply Set.infinite_range_of_injective
  exact fun m n e => hm.injective (congrArg key e)

omit [Fintype I] [MeasurableSpace X] [StandardBorelSpace X] in
theorem along {Y : Type} {f : X → X} {g : Y → Y} (p : X → Y)
    (edge : ∀ x, Meet g (p x) (p (f x))) {x y} (h : Meet f x y) : Meet g (p x) (p y) := by
  have aux (z : X) (n : ℕ) : Meet g (p z) (p (f^[n] z)) := by
    induction n with
    | zero => exact Meet.refl _
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (edge _)
  obtain ⟨m,n,h⟩ := h
  exact (aux x m).trans (by rw [h]; exact (aux y n).symm)

omit [StandardBorelSpace X] in
theorem project_orbits (x) : Meet (RayMap.forward q) (A.site x) (A.site (A.walk hs q x)) := by
  unfold walk
  split
  · rename_i h
    rw [(A.picked hs q h).1]
    exact Meet.refl _
  · rw [(A.picked hs q (A.len_pos hs _)).1]
    exact Meet.edge _

omit [StandardBorelSpace X] in
theorem single_site {u i} (h : i < A.len hs u) :
    Meet (A.walk hs q) (A.pick hs q u 0) (A.pick hs q u i) := by
  induction i with
  | zero => exact Meet.refl _
  | succ i ih =>
    have h' : i < A.len hs u := by omega
    apply (ih h').trans
    have hm := Meet.edge (f := A.walk hs q) (A.pick hs q u i)
    obtain ⟨ht,hp⟩ := A.picked hs q h'
    rwa [walk,hp,ht,ite_eq_left h] at hm

omit [StandardBorelSpace X] in
theorem next_site (u) : Meet (A.walk hs q) (A.pick hs q u 0) (A.pick hs q (RayMap.forward q u) 0) := by
  have hl := A.len_pos hs u
  have hh : A.len hs u - 1 < A.len hs u := by omega
  apply (A.single_site hs q hh).trans
  have hm := Meet.edge (f := A.walk hs q) (A.pick hs q u (A.len hs u - 1))
  obtain ⟨ht,hp⟩ := A.picked hs q hh
  rwa [walk,hp,ht,ite_eq_right (by omega)] at hm

theorem inflate_transversal : Transversal (A.inflate hs q)
    {x | q.height (A.site x) = 0 ∧ A.ord hs q x = 0} := by
  have := A.roots.standardBorel
  refine ⟨((q.measurable_height.comp A.site_borel) (MeasurableSet.singleton 0)).inter
    (A.ord_borel hs q 0),fun x => ?_⟩
  obtain ⟨u,⟨hu,hm⟩,uniq⟩ := (transversal q).2 (A.site x)
  obtain ⟨ht,hp⟩ := A.picked hs q (A.len_pos hs u)
  refine ⟨A.pick hs q u 0,⟨⟨by rw [ht]; exact hu,hp⟩,?_⟩,?_⟩
  · have he := A.single_site hs q (A.ord_lt hs q x)
    rw [A.pick_self] at he
    exact he.symm.trans (along (fun v => A.pick hs q v 0) (A.next_site hs q) hm)
  · rintro z ⟨⟨hz,hz'⟩,he⟩
    have hsite := uniq (A.site z) ⟨hz,along A.site (A.project_orbits hs q) he⟩
    rw [← hsite,← hz',A.pick_self]

end Sites
end Paper7.Ordering
