import Paper2.TowerBuild
import Paper2.TowerStack
import Paper2.ValueLimit
import Paper2.SignedFilling

/-!
# The minimal return map in §§5 and 10.2

In the signed case a single proper subclopen has the value of the
entire remainder. In the cone case each row of a refinement gives
one piece which fits in the new base. Neither case uses subtraction
of values in the tower argument.
-/
noncomputable section

open Classical TopologicalSpace
namespace Paper2.Towers
open Cells Filling Pairing Avoidance
variable {X Q J : Type*} [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X]
  [Nonempty X] [AddCommMonoid Q]

omit [Nonempty X] in
theorem reduce_splitting {μ : Set X → Q} (h : Splitting μ) (hs : SimpleCone Q)
    (hr : Refines Q) : CanReduce μ := by
  intro s R hc hn hu
  obtain ⟨n,_,a,ha,hb⟩ := split_below hs hr (μ (s.B \ R)) _ (h.detects _ hc hn)
  obtain ⟨P,hp,hd,hU,hv⟩ := h.split_family (s.cl.diff hc) a ha
  apply s.reduce h.toClopenValue (homogeneous_splitting h) hc hu P hp hd hU
  intro i hi
  obtain ⟨w,hw⟩ := hb i
  obtain ⟨D,hD,he,_⟩ := h.split_value R hc _ _ hw
  have eq := (hv i).trans he.symm
  exact ⟨_,hc.inter hD,(h.nonempty_iff (hc.inter hD)).mpr
    (eq ▸ h.detects _ (hp i) hi),Set.inter_subset_left,eq⟩

/-- **Lemma 7** on the given space with its given value. -/
theorem lemma7 {μ : Set X → Q} (h : Splitting μ) (hs : SimpleCone Q) (hr : Refines Q) :
    ∃ L : X ≃ₜ X, (∀ U, IsClopen U → μ (L '' U) = μ U) ∧
      ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y} :=
  minimal (reduce_splitting h hs hr)

omit [Nonempty X] in
theorem reduce_signed {a : J → Set X → ℚ} (h : ∀ j, ClopenCharge (a j))
    (hf : Fills a) : CanReduce (vector a) := by
  intro s R hc hn hu
  let P := fun _ : Fin 1 => s.B \ R
  apply s.reduce (vector_value h) (homogeneous_filling h hf) hc hu P
    (fun _ => s.cl.diff hc) (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (by
      ext x
      exact Set.mem_iUnion.trans ⟨fun ⟨_,hx⟩ => hx,fun hx => ⟨0,hx⟩⟩)
  intro i _
  obtain ⟨D,hD,hne,hsub,he⟩ := hf _ hc hn (vector a (P i))
  exact ⟨D,hD,hne,hsub.1,(funext he).symm⟩

/-- The return and the simultaneous filling charge of §5. -/
theorem signed_return (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [ZeroDimensionalSpace X] [PerfectSpace X] [Finite J] (total : J → ℚ) :
    ∃ (a : J → Set X → ℚ) (L : X ≃ₜ X), (∀ j, ClopenCharge (a j)) ∧
      (∀ j, a j Set.univ = total j) ∧ Fills a ∧
      (∀ U, IsClopen U → ∀ j, a j (L '' U) = a j U) ∧
      ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y} := by
  obtain ⟨a,ha,ht,hf⟩ := exists_filling X total
  obtain ⟨L,hL,hd⟩ := minimal (reduce_signed ha hf)
  exact ⟨a,L,ha,ht,hf,fun U hu => congrFun (hL U hu),hd⟩

theorem valued_return (X Q : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [ZeroDimensionalSpace X] [PerfectSpace X] [Countable Q] [AddCommMonoid Q]
    (hs : SimpleCone Q) (hr : Refines Q) (hd : DivisibleCone Q)
    (hc : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0) (q : Q) (hq : q ≠ 0) :
    ∃ (μ : Set X → Q) (L : X ≃ₜ X), Splitting μ ∧ μ Set.univ = q ∧
      (∀ U, IsClopen U → μ (L '' U) = μ U) ∧
      ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y} := by
  obtain ⟨μ,h,ht⟩ := ValueStage.realize X hr hd hc q hq
  obtain ⟨L,hL⟩ := lemma7 h hs hr
  exact ⟨μ,L,h,ht,hL⟩

end Paper2.Towers
