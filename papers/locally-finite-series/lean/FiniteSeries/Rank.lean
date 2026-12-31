import FiniteSeries.Words
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # §2.1. A countable measurable ranking of finite subgroup orbits -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

/-- A list of moves between K-orbits. Right multiplication by K
preserves the list up to left K-cosets. Repeated moves are allowed. -/
def Closed (K : Subgroup G) (W : Finset G) :=
  ∀ t ∈ W, ∀ a ∈ K, ∃ u ∈ W, ∃ b ∈ K, t*a = b*u

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem label (K : Subgroup G) (f : (↑K : Set G).Finite) :
    ∃ u : X → X, Measurable u ∧ (∀ a ∈ K, ∀ x, u (a • x) = u x) ∧
      ∀ x y, u x = u y → ∃ a ∈ K, a • x = y := by
  let := f.fintype
  let e := (Fintype.equivFin K).symm
  obtain ⟨v,m⟩ := MeasureTheory.exists_measurableEmbedding_real X
  let good (i : Fin (Fintype.card K)) (x : X) :=
    ∀ a : K, v ((e i).val • x) ≤ v (a.val • x)
  have b (i) : Measurable (good i) := Measurable.forall fun a : K =>
    (measurableSet_le (m.measurable.comp (measurable_const_smul _))
      (m.measurable.comp (measurable_const_smul _))).mem
  have ex (x) : ∃ i, good i x := by
    obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image (fun a : K => v (a.val • x))
      Finset.univ_nonempty
    obtain ⟨i,rfl⟩ := e.surjective a
    exact ⟨i, fun a => ha a (Finset.mem_univ _)⟩
  obtain ⟨i,mi,hi,_⟩ := first_piece good b ex
  let g (x) := e (i x)
  let u (x) := (g x).val • x
  have mu : Measurable u := by
    intro s hs
    have eq : u ⁻¹' s = ⋃ j, {x | i x = j} ∩ (fun x => (e j).val • x) ⁻¹' s := by
      ext x
      simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      constructor
      · exact fun h => ⟨_,rfl,h⟩
      · rintro ⟨_,rfl,h⟩; exact h
    rw [eq]
    exact MeasurableSet.iUnion fun j => (mi j).setOf.inter ((measurable_const_smul _) hs)
  refine ⟨u,mu,?_,?_⟩
  · intro a ha x
    apply m.injective
    apply le_antisymm
    · simpa [u,g,mul_smul] using hi (a • x) (g x * (⟨a,ha⟩ : K)⁻¹)
    · simpa [u,g,mul_smul] using hi x (g (a • x) * (⟨a,ha⟩ : K))
  · intro x y h
    exact ⟨_,K.mul_mem (K.inv_mem (g y).property) (g x).property,
      by rw [mul_smul];exact (congrArg (fun z => (g y).val⁻¹ • z) h).trans (inv_smul_smul _ _)⟩

theorem rank (K : Subgroup G) (f : (↑K : Set G).Finite)
    (W : Finset G) (cl : Closed K W) :
    ∃ r : X → ℕ, Measurable r ∧ (∀ a ∈ K, ∀ x, r (a • x) = r x) ∧
      ∀ t ∈ W, ∀ x, r (t • x) = r x → ∃ a ∈ K, a • x = t • x := by
  obtain ⟨u,mu,iu,sep⟩ := label (X := X) K f
  obtain ⟨a,ma,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let Z := (↥W → ℕ) × (↥W → Bool)
  obtain ⟨e,onto⟩ := exists_surjective_nat Z
  let matchBit (p : Z) (x : X) := ∀ j : ↥W, a (u x) (p.1 j) = p.2 j
  let ok (p : Z) (x : X) := matchBit p x ∧
    ∀ t : ↥W, matchBit p (t.val • x) → u (t.val • x) = u x
  have mb (p) : Measurable (matchBit p) := Measurable.forall fun j : ↥W =>
    (((measurable_pi_apply (p.1 j)).comp ma).comp mu).eq measurable_const
  have test (p) : Measurable (ok p) := (mb p).and (Measurable.forall fun t : ↥W =>
    ((mb p).comp (measurable_const_smul _)).imp
      ((mu.comp (measurable_const_smul _)).eq mu))
  have ex (x) : ∃ n, ok (e n) x := by
    have hit (t : ↥W) : ∃ i, a (u (t.val • x)) i = a (u x) i → u (t.val • x) = u x := by
      by_contra! no
      exact (no 0).2 (inj (funext fun i => (no i).1))
    choose k hk using hit
    obtain ⟨n,h⟩ := onto (k,fun t => a (u x) (k t))
    exact ⟨n, by rw [h]; exact ⟨fun _ => rfl,fun t ht => hk t (ht t)⟩⟩
  let r x := Nat.find (ex x)
  have inv (p) (g) (hg : g ∈ K) (x) (h : ok p x) : ok p (g • x) := by
    refine ⟨by unfold matchBit;rw [iu _ hg]; exact h.1,?_⟩
    intro t mt
    obtain ⟨b,hb,c,hc,eq⟩ := cl _ t.property g hg
    have q : u (t.val • g • x) = u (b • x) := by
      rw [← mul_smul,eq,mul_smul,iu _ hc]
    rw [q,iu _ hg]
    exact h.2 ⟨b,hb⟩ (by unfold matchBit at *;rw [q] at mt;exact mt)
  have m : Measurable r := Measurable.find (f := fun n _ => n)
    (fun _ => measurable_const) (fun i => (test (e i)).setOf) ex
  refine ⟨r,m,?_,?_⟩
  · intro g hg x
    apply le_antisymm
    · exact Nat.find_min' (ex _) (inv _ _ hg _ (Nat.find_spec (ex x)))
    · apply Nat.find_min' (ex x)
      simpa using inv _ _ (K.inv_mem hg) _ (Nat.find_spec (ex (g • x)))
  · intro t ht x h
    have v : ok (e (r (t • x))) (t • x) := Nat.find_spec (ex (t • x))
    rw [h] at v
    exact sep _ _ ((Nat.find_spec (ex x)).2 ⟨t,ht⟩ v.1).symm
end Paint
end FiniteSeries
