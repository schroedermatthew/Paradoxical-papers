import Mathlib.Combinatorics.SimpleGraph.Basic
import Paper7.SurplusProbability
import Paper7.SurplusInjection
import Paper7.Mass
import Paper7.Spare
import Paper7.Classification

/-! # Paper 7, §§2.1–2.2 and 8. Theorem B(a) -/

open Function Filter Paper7.Pairing Paper7.Flow
namespace Paper7
variable {G X J : Type} [Group G] [MulAction G X]

/-- The undirected orbit graph, with loops suppressed. -/
def orbitGraph (s : J → G) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ j, s j • x = y ∨ s j • y = x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ e => e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def square (E : SimpleGraph X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (E.Adj x y ∨ ∃ z, E.Adj x z ∧ E.Adj z y)
  symm := by
    constructor
    rintro _ _ ⟨hne, h | ⟨z,hz,hy⟩⟩
    · exact ⟨hne.symm,.inl h.symm⟩
    · exact ⟨hne.symm,.inr ⟨z,hy.symm,hz.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The two letters of a routing word give actual adjacency in the square,
even if one is absent or fixes the point where it is applied. -/
theorem in_square (s : J → G) (w : Word J) (x : X) (h : eval (moves s) w x ≠ x) :
    (square (orbitGraph s)).Adj x (eval (moves s) w x) := by
  let y := eval (moves s) w x
  let z := go (moves s) w.1 x
  have a : x ≠ z → (orbitGraph s).Adj x z := by
    intro e
    refine ⟨e,?_⟩
    unfold z at *
    cases hw : w.1 with
    | none => exact (e (by rw [hw]; rfl)).elim
    | some j => exact ⟨j, .inl rfl⟩
  have b : z ≠ y → (orbitGraph s).Adj z y := by
    intro e
    change z ≠ back (moves s) w.2 z at e
    refine ⟨e,?_⟩
    change ∃ j, s j • z = back (moves s) w.2 z ∨ s j • back (moves s) w.2 z = z
    cases hw : w.2 with
    | none => exact (e (by rw [hw]; rfl)).elim
    | some j => exact ⟨j,.inr ((moves s j).apply_symm_apply z)⟩
  change (square (orbitGraph s)).Adj x y
  refine ⟨h.symm, ?_⟩
  by_cases ex : x = z
  · exact .inl (ex.symm ▸ b (ex ▸ (show x ≠ y from h.symm)))
  by_cases ey : z = y
  · exact .inl (ey ▸ a ex)
  exact .inr ⟨z,a ex,b ey⟩

variable [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]

omit [CompactSpace X] [T2Space X] in
theorem partner_measurable [Fintype J] (s : J → G) (w : X → Word J) (hw : BorelChoice w) :
    Measurable (fun x => eval (moves s) (w x) x) := by
  have forward : ∀ i, Continuous (go (moves s) i : X → X) := by
    rintro (_|i)
    · exact continuous_id
    · exact continuous_const_smul (s i)
  have backward : ∀ i, Continuous (back (moves s) i : X → X) := by
    rintro (_|i)
    · exact continuous_id
    · exact continuous_const_smul (s i)⁻¹
  intro t ht
  have e : (fun x => eval (moves s) (w x) x) ⁻¹' t =
      ⋃ j : Word J, {x | w x = j} ∩ eval (moves s) j ⁻¹' t := by ext; simp
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    (hw j).inter (((backward j.2).comp (forward j.1)).measurable ht)

variable [Nonempty X]

/-- §2.2. The obstruction to an amplified packing is exactly an invariant
probability. The reverse direction uses the masses of the individual pieces. -/
theorem probability_criterion : (¬ HasProbability G X) ↔ ∃ n, Packs G X (n+1) n := by
  refine ⟨surplus_packs, ?_⟩
  rintro ⟨n,h⟩
  exact no_probability (fun g => (continuous_const_smul g).measurable) h

theorem spare_equivalence [StandardBorelSpace X] (no : ¬ HasProbability G X) :
    ∃ n, BorelEquiv G X n (n+1) := by
  obtain ⟨n,h⟩ := surplus_packs no
  exact ⟨n,spare_copy (fun g => (continuous_const_smul g).measurable) h (by omega)⟩

/-- Theorem B(a). For any finite generating alphabet the same partner
function witnesses the matching and, in dimension zero, the Baire-one
word choice. Loops are excluded by the fixed-point test.
The statement also works without metrizability or symmetry of the alphabet. -/
theorem theoremB_a [Fintype J] (s : J → G)
    (hgen : ∀ g : G, ∃ l : List J, (l.map s).prod = g)
    (no : ¬ HasProbability G X) :
    ∃ w : X → Word J, BorelChoice w ∧
      Measurable (fun x => eval (moves s) (w x) x) ∧
      Involutive (fun x => eval (moves s) (w x) x) ∧
      (∀ x, (square (orbitGraph s)).Adj x (eval (moves s) (w x) x)) ∧
      (ZeroDimensionalSpace X → ∃ v : ℕ → X → Word J,
        (∀ m, IsLocallyConstant (v m)) ∧ ∀ x, ∀ᶠ m in atTop, v m x = w x) := by
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  by_cases h : ZeroDimensionalSpace X
  · obtain ⟨n,l,hl,hi⟩ := surplus_clopen no
    obtain ⟨w,⟨v,hv,he⟩,hw,hf⟩ := theoremB_a_baire_of_injection s hgen
      (fun g => continuous_const_smul g) l hl hi
    have hb : BorelChoice w := borel_limit
      (fun m j => ((hv m).isClopen_fiber j).1.measurableSet) he
    exact ⟨w,hb,partner_measurable s w hb,hw,fun x => in_square s _ x (hf x),
      fun _ => ⟨v,hv,he⟩⟩
  · obtain ⟨n,hp⟩ := surplus_packs no
    obtain ⟨w,hb,hm,hw,hf⟩ := theoremB_a_borel s hgen
      (fun g => (continuous_const_smul g).measurable) hp
    exact ⟨w,hb,hm,hw,fun x => in_square s _ x (hf x),fun hh => (h hh).elim⟩

end Paper7
