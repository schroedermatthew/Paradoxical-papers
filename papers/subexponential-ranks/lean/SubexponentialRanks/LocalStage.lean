import SubexponentialRanks.Selection
import SubexponentialRanks.Sparse

/-! # §§3–4. Prediction and Borel marking at one cap -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Marking
variable {X : Type} [MeasurableSpace X] {R : X → X → Prop}
    {w : X → ℕ}

def D (R : X → X → Prop) (w : X → ℕ) (i : ℕ) := Branch.Live R univ w (i+1)

structure Stage (R : X → X → Prop) (w : X → ℕ) (i L : ℕ) (ε : ℝ) where
  H : X → ℝ
  P : X → X
  test : Measurable H
  positive : ∀ x, 0 ≤ H x
  score : ∀ x ∈ D R w i, ∀ y ∈ D R w i, R x y →
    H y - H x ≤ ε - (if y = P x then 0 else 1)
  mark : ∀ S : X → Prop, Measurable S → (∀ x, S x → x ∈ D R w i) →
    ∃ M : X → Prop, Measurable M ∧ (∀ x, M x → S x) ∧
      (∀ x, S x → ∃ j, j ≤ Orbit.J (i+1) L ∧ M (P^[j] x)) ∧
      ∀ x n, number M (fun j => P^[j] x) n ≤ (n:ℝ)/L + 2

variable [StandardBorelSpace X]

theorem make_stage (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x)
    (m : Measurable w) (pass : ∀ x, Pass R univ w x)
    (deg : ∀ x, {y | R y x}.ncard ≤ w x)
    (i : ℕ) {L : ℕ} (l : 2 ≤ L) {ε : ℝ} (e : 0 < ε) :
    Nonempty (Stage R w i L ε) := by
  let A := Branch.Live R univ w (i+1)
  have a : MeasurableSet A := Branch.measurable_live G MeasurableSet.univ m _
  let inst : StandardBorelSpace ↥A := a.standardBorel
  obtain ⟨P,H,mp,mh,edge,pos,q⟩ := Branch.select G (fun x (_ : x ∈ univ) => pass x)
    (Nat.succ_pos i) e
  have cnt : Orbit.Fibers P (i+1) := by
    intro x
    have inj : InjOn Subtype.val {y | P y = x} := Subtype.val_injective.injOn
    have sub : MapsTo Subtype.val {y | P y = x} {y | R y x.val} := by
      rintro y (g : P y = x)
      rw [← g]
      exact edge _
    exact ⟨(F.finite x.val).of_injOn sub inj,
      (ncard_le_ncard_of_injOn _ sub inj (F.finite _)).trans
        ((deg _).trans (Branch.start x.prop).2)⟩
  have free (x : ↥A) : Function.Injective fun j : ℕ => P^[j] x := by
    have step (j k : ℕ) : Relation.TransGen R (P^[j] x).val (P^[j+k+1] x).val := by
      induction k with
      | zero =>
        rw [add_zero,Function.iterate_succ_apply']
        exact .single (edge _)
      | succ k ih =>
        rw [← Nat.add_assoc,Function.iterate_succ_apply']
        exact ih.tail (edge _)
    have ne (j k : ℕ) (l : j < k) : P^[j] x ≠ P^[k] x := by
      intro h
      have z := step j (k-j-1)
      rw [show j+(k-j-1)+1 = k by omega,h] at z
      exact acyclic _ z
    intro j k h
    exact le_antisymm (le_of_not_gt fun g => ne _ _ g h.symm) (le_of_not_gt fun g => ne _ _ g h)
  let p (x : X) := if h : x ∈ A then (P ⟨x,h⟩).val else x
  let v (x : X) := if h : x ∈ A then H ⟨x,h⟩ else 0
  have ev (x : ↥A) : v x.val = H x := dite_eq_left x.prop
  have ep (x : ↥A) : p x.val = (P x).val := dite_eq_left x.prop
  have pow (x : ↥A) (j) : p^[j] x.val = (P^[j] x).val := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' P,ih,ep]
  refine ⟨v,p,mh.dite measurable_const a,?_,?_,?_⟩
  · intro x
    unfold v
    split
    · exact pos _
    · exact le_rfl
  · intro x hx y hy t
    let u : ↥A := ⟨x,hx⟩
    let z : ↥A := ⟨y,hy⟩
    change v z.val - v u.val ≤ ε - (if z.val = p u.val then 0 else 1)
    rw [ev,ev,ep]
    have b := q u z t
    split
    · next g => rwa [ite_eq_left (show z = P u from Subtype.ext g)] at b
    · next g => rwa [ite_eq_right (show z ≠ P u from fun h => g (congrArg Subtype.val h))] at b
  intro S ms sub
  obtain ⟨M,test,b,hit,sparse⟩ := Orbit.lemma2 mp cnt free l (ms.comp measurable_subtypeVal)
  let T (x : X) := if h : x ∈ A then M ⟨x,h⟩ else False
  have mt (x : ↥A) : T x.val = M x := dite_eq_left x.prop
  refine ⟨T,test.dite measurable_const a,?_,?_,?_⟩
  · intro x
    unfold T
    split
    · exact b _
    · exact False.elim
  · intro x hx
    let y : ↥A := ⟨x,sub x hx⟩
    obtain ⟨j,k,g⟩ := hit y hx
    exact ⟨j,k,by change T (p^[j] y.val); rwa [pow,mt]⟩
  intro x n
  by_cases h : x ∈ A
  · let y : ↥A := ⟨x,h⟩
    change number T (fun j => p^[j] y.val) n ≤ _
    unfold number
    simp_rw [pow,mt]
    exact sparse y n
  have a (j) : p^[j] x = x := Function.iterate_fixed (show p x = x from dite_eq_right h) j
  simp [number,a,T,h]
  positivity

end Marking
end SubexponentialRanks
