import SparseErrors.Values

/-! # §4.2. Integration of finite-valued functions against finitely additive probabilities -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open Accounting

structure Charge (X : Type) [MeasurableSpace X] where
  p : Set X → ℝ
  nonneg : ∀ A, MeasurableSet A → 0 ≤ p A
  whole : p Set.univ = 1
  add : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → p (A ∪ B) = p A + p B

namespace Charge
variable (μ : Charge X)

theorem empty : μ.p ∅ = 0 := by
  have t := μ.add ∅ ∅ MeasurableSet.empty MeasurableSet.empty (by simp)
  simpa using t.symm

theorem parts {I : Type} (w : X → I) (mw : ∀ i, MeasurableSet {x | w x = i}) (s : Finset I) :
    μ.p {x | w x ∈ s} = ∑ i ∈ s, μ.p {x | w x = i} := by
  induction s using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i s hi ih =>
    have m : MeasurableSet {x | w x ∈ s} := by
      have h : {x | w x ∈ s} = ⋃ j ∈ s, {x | w x = j} := by ext; simp
      rw [h]
      exact MeasurableSet.biUnion s.countable_toSet fun j _ => mw j
    have disj : Disjoint {x | w x = i} {x | w x ∈ s} := Set.disjoint_left.mpr
      (fun x hx hy => hi ((show w x = i from hx) ▸ (show w x ∈ s from hy)))
    simp only [Finset.sum_insert hi, Finset.mem_insert,Set.ofPred_or,μ.add _ _ (mw i) m disj,ih]


theorem finite_range {f : X → ℝ} (gf : Good f) : (Set.range f).Finite := by
  obtain ⟨Q,h⟩ := gf.finite
  exact (Q.finite_toSet.image (fun q : ℚ => (q : ℝ))).subset (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨q,hq,eq⟩ := h x
    exact ⟨q,hq,eq.symm⟩)

def I (f : X → ℝ) := if h : (Set.range f).Finite then
  ∑ v ∈ h.toFinset, v * μ.p {x | f x = v} else 0

theorem refine_sum {J : Type} (w : X → J) (mw : ∀ j, MeasurableSet {x | w x = j})
    (hw : (Set.range w).Finite) (a : J → ℝ) :
    μ.I (a ∘ w) = ∑ j ∈ hw.toFinset, a j * μ.p {x | w x = j} := by
  have g : (Set.range (a ∘ w)).Finite := by rw [Set.range_comp]; exact hw.image a
  rw [I,dite_eq_left g]
  have sub : ∀ j ∈ hw.toFinset, a j ∈ g.toFinset := by
    intro j hj
    obtain ⟨x,rfl⟩ := hw.mem_toFinset.mp hj
    exact g.mem_toFinset.mpr ⟨x,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to sub (fun j => a j * μ.p {x | w x = j})]
  apply Finset.sum_congr rfl
  intro v _
  have eq : {x | (a ∘ w) x = v} =
      {x | w x ∈ hw.toFinset.filter (fun j => a j = v)} := by
    ext x
    simp
  rw [eq,μ.parts w mw,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

variable {f g : X → ℝ}

theorem joint (gf : Good f) (gg : Good g) (a : ℝ × ℝ → ℝ) :
    μ.I (fun x => a (f x,g x)) =
      ∑ j ∈ ((finite_range gf).prod (finite_range gg) |>.subset
        (show Set.range (fun x => (f x,g x)) ⊆ _ from by
          rintro _ ⟨x,rfl⟩; exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩)).toFinset,
          a j * μ.p {x | (f x,g x) = j} :=
  μ.refine_sum (fun x => (f x,g x)) (fun _ =>
    ((gf.meas.prodMk gg.meas).eq measurable_const).setOf) _ a

theorem plus (gf : Good f) (gg : Good g) :
    μ.I (fun x => f x + g x) = μ.I f + μ.I g := by
  rw [μ.joint gf gg (fun z => z.1+z.2),μ.joint gf gg Prod.fst,μ.joint gf gg Prod.snd]
  simp only [add_mul,Finset.sum_add_distrib]

theorem mono (gf : Good f) (gg : Good g) (le : ∀ x, f x ≤ g x) : μ.I f ≤ μ.I g := by
  rw [μ.joint gf gg Prod.fst,μ.joint gf gg Prod.snd]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨x,rfl⟩ : j ∈ Set.range (fun x => (f x,g x)) := by simpa using hj
  exact mul_le_mul_of_nonneg_right (le x) (μ.nonneg _
    ((gf.meas.prodMk gg.meas).eq measurable_const).setOf)

end Charge
end SparseErrors
