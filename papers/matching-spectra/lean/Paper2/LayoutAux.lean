import Paper2.Layout
import Paper2.SignedFilling
import Paper2.ThreeSheets

/-!
# §7.1. Auxiliary vertex space and its charges

Give each auxiliary site its own Cantor stream. A clopen meeting one site
can realize any requested vector by filling inside that site alone.
-/

noncomputable section
open Classical TopologicalSpace

namespace Paper2.Layout

variable {d t : ℕ} {g : Fin t → ℕ}

instance : Nonempty (Aux d g) := ⟨.p₀⟩
instance : TopologicalSpace (Aux d g) := ⊥
instance : DiscreteTopology (Aux d g) := ⟨rfl⟩
instance : MeasurableSpace (Aux d g) := ⊤
instance : BorelSpace (Aux d g) := ⟨borel_eq_top_of_discrete.symm⟩

theorem aux_perfect : PerfectSpace (Aux d g × Graph.Stream) := by
  constructor
  rintro ⟨a, x⟩ _
  apply accPt_iff_nhds.mpr
  intro U hU
  have : PerfectSpace Graph.Stream := perfect_binary_streams
  obtain ⟨y, ⟨hy, _⟩, hne⟩ := accPt_iff_nhds.mp
    (PerfectSpace.univ_preperfect x (Set.mem_univ _)) (Prod.mk a ⁻¹' U)
    ((Continuous.prodMk_right a).continuousAt hU)
  exact ⟨(a, y), ⟨hy, Set.mem_univ _⟩, fun he => hne (congrArg Prod.snd he)⟩

/-- Only the last class contributes. Its row has exactly d occurrences,
including multiplicities when entries coincide. -/
theorem mass_sum (hd : 3 ≤ d) (k : Index d g) :
    (∑ e : Cell d g, Aux.mass k (.j₀ e)) = d := by
  let c : Class d := ⟨Fin.last d, by simp only [Fin.val_last]; omega⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · have hs := total_occurrences k.property
    rw [Finset.sum_subtype (p := fun z => z ∈ Set.Iic g)
      _ (fun _ => Finset.mem_Iic.trans Set.mem_Iic.symm)] at hs
    simpa [Aux.mass, c] using hs
  · intro b _ hb
    have ne : b.val ≠ Fin.last d := fun h => hb (Subtype.ext h)
    simp [Aux.mass, ne]

/-- Match sites across sides by their charge, including the zero sites. -/
private def exchange : Aux d g → Aux d g
  | .r₀ e => .j₁ e
  | .j₁ e => .r₀ e
  | .j₀ e => .r₁ e
  | .r₁ e => .j₀ e
  | .p₀ => .p₁
  | .p₁ => .p₀

private theorem mass_balance (k : Index d g) :
    (∑ a : Aux d g, if a.left then Aux.mass k a else 0) =
      ∑ a : Aux d g, if ¬a.left then Aux.mass k a else 0 := by
  have h : Function.Involutive (exchange (d := d) (g := g)) := by
    intro a
    cases a <;> rfl
  refine Fintype.sum_equiv (show Aux d g ≃ Aux d g from ⟨exchange, exchange, h, h⟩)
    _ _ (fun a => ?_)
  change (if a.left then Aux.mass k a else 0) =
    if ¬(exchange a).left then Aux.mass k (exchange a) else 0
  cases a <;> simp [exchange, Aux.left, Aux.mass]

/-- Sum the charges on finitely many clopen fibers. This gives the
prescribed total on every union of whole fibers. -/
theorem finite_fibers {A K : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite K] (w : K → A → ℚ) :
    ∃ μ : K → Set (A × Graph.Stream) → ℚ, (∀ k, ClopenCharge (μ k)) ∧ Filling.Fills μ ∧
      ∀ k (p : A → Prop), μ k {x | p x.1} = ∑ a : A, if p a then w k a else 0 := by
  have : PerfectSpace Graph.Stream := perfect_binary_streams
  choose ν hν ht hf using fun a : A => Filling.exists_filling Graph.Stream (fun k => w k a)
  have hz (a : A) (k : K) : ν a k ∅ = 0 := by
    simpa using hν a k ∅ ∅ isClopen_empty isClopen_empty
  let μ (k : K) (U : Set (A × Graph.Stream)) := ∑ a : A, ν a k (Prod.mk a ⁻¹' U)
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro k U V hu hv
    unfold μ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hν a k _ _
      (hu.preimage (Continuous.prodMk_right a)) (hv.preimage (Continuous.prodMk_right a))
  · rintro U hu ⟨⟨a, x⟩, hx⟩ v
    obtain ⟨D, hd, ⟨y, hy⟩, hs, he⟩ :=
      hf a _ (hu.preimage (Continuous.prodMk_right a)) ⟨x, hx⟩ v
    let E : Set (A × Graph.Stream) := {z | z.1 = a ∧ z.2 ∈ D}
    have hc : IsClopen E := ((isClopen_discrete ({a} : Set A)).preimage continuous_fst).inter
      (hd.preimage continuous_snd)
    refine ⟨E, hc, ⟨(a, y), rfl, hy⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨b, z⟩ ⟨h, hz⟩
      change b = a at h
      subst b
      exact hs.1 hz
    · exact fun h => hs.2 (fun _ hu => (h hu).2)
    · intro k
      unfold μ
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · rw [show Prod.mk a ⁻¹' E = D by ext; simp [E], he]
      · intro b _ h
        rw [show Prod.mk b ⁻¹' E = ∅ by ext; simp [E, h], hz]
  · intro k p
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : p a
    · have e : Prod.mk a ⁻¹' {x : A × Graph.Stream | p x.1} = Set.univ :=
        Set.eq_univ_of_forall (fun _ => hp)
      rw [e, ht, ite_eq_left hp]
    · have e : Prod.mk a ⁻¹' {x : A × Graph.Stream | p x.1} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ => hp)
      rw [e, hz, ite_eq_right hp]

/-- The auxiliary charges are balanced across the two sides, and every
individual site has the prescribed coordinate values. -/
theorem auxiliary (_hd : 3 ≤ d) (g : Fin t → ℕ) :
    ∃ μ : Index d g → Set (Aux d g × Graph.Stream) → ℚ,
      (∀ k, ClopenCharge (μ k)) ∧ Filling.Fills μ ∧
      (∀ k, μ k {x | x.1.left} = μ k {x | x.1.left}ᶜ) ∧
      (∀ k a, μ k {x | x.1 = a} = Aux.mass k a) := by
  have : Finite (Index d g) := Rooted.Rows.finite_coordinates g
  obtain ⟨μ, hc, hf, ht⟩ := finite_fibers (Aux.mass (d := d) (g := g))
  refine ⟨μ, hc, hf, ?_, ?_⟩
  · intro k
    refine (ht k Aux.left).trans ((mass_balance k).trans ?_)
    refine Eq.trans ?_ (ht k (fun a => ¬a.left)).symm
    refine Finset.sum_congr rfl fun a _ => ?_
    split <;> rfl
  · intro k a
    rw [ht k (fun b => b = a)]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun _ _ h => ite_eq_right h

end Paper2.Layout
