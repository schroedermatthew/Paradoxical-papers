import Paper8.WreathDefs
import Paper8.FiniteConjugation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-! A strengthening of §5.2 for arbitrary permutation actions.
The values of a shifted lamp on the support of a fixed second lamp
determine their conjugate. There are only finitely many such records. -/

noncomputable section
namespace Paper8.Wreath
open SemidirectProduct
variable {G Q I : Type} [Group G] [Group Q] [MulAction Q I]

/-- The range of one lamp configuration is finite, even for an
infinite lamp group and infinitely many coordinates. -/
lemma finite_values (s : lamps G I) : (Set.range s.val).Finite := by
  have h : (Function.mulSupport s.val).Finite := s.property
  apply ((h.image s.val).insert 1).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi : s.val i = 1
  · exact Or.inl hi
  · exact Or.inr ⟨i,hi,rfl⟩

def lampConjugate (s t : lamps G I) (q : Q) : lamps G I :=
  let a := lampShift G Q I q⁻¹ s
  a * t * a⁻¹

theorem lampConjugate_apply (s t : lamps G I) (q : Q) (i : I) :
    (lampConjugate s t q).val i = s.val (q • i) * t.val i * (s.val (q • i))⁻¹ := by
  change ((lampShift G Q I q⁻¹) s).val i * t.val i * (((lampShift G Q I q⁻¹) s).val i)⁻¹ = _
  rw [shift_apply,inv_inv]

/-- For a fixed pair of lamps, allow every possible coordinate shift.
Only the restriction to the support of t can affect the answer. -/
theorem finite_lamp_conjugates (Q : Type) [Group Q] [MulAction Q I] (s t : lamps G I) :
    (Set.range (lampConjugate (Q := Q) s t)).Finite := by
  let J := Function.mulSupport t.val
  let V := Set.range s.val
  let : Finite J := Set.Finite.to_subtype (show J.Finite from t.property)
  let : Finite V := (finite_values s).to_subtype
  let code (q : Q) (j : J) : V := ⟨s.val (q • j.val),Set.mem_range_self _⟩
  choose q hq using fun z : Set.range (lampConjugate (Q := Q) s t) => z.property
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun z => code (q z))
  intro x y he
  apply Subtype.ext
  rw [← hq x,← hq y]
  apply Subtype.ext
  funext i
  rw [lampConjugate_apply,lampConjugate_apply]
  by_cases hi : t.val i = 1
  · simp [hi]
  · have eq : s.val (q x • i) = s.val (q y • i) :=
      congrArg Subtype.val (congrFun he ⟨i,hi⟩)
    rw [eq]

def shiftConjugate (s t : Wreath G Q I) (q : Q) : Wreath G Q I :=
  let a := (inr q)⁻¹ * s * inr q
  a * t * a⁻¹

theorem shiftConjugate_eq (s t : Wreath G Q I)
    (hs : projection G Q I s = 1) (ht : projection G Q I t = 1) (q : Q) :
    shiftConjugate s t q = inl (lampConjugate s.left t.left q) := by
  have pure (x : Wreath G Q I) (hx : projection G Q I x = 1) :
      x = inl x.left := SemidirectProduct.ext rfl hx
  conv_lhs => rw [pure s hs,pure t ht]
  simp only [shiftConjugate,lampConjugate,map_mul,map_inv,inl_aut_inv]

/-- In §5.1 one can take every lift to have zero lamp part and leave
its quotient unchanged. The same finite set works for every q at once. -/
theorem all_shifts (G Q I : Type) [Group G] [Group Q] [MulAction Q I]
    (S T : Finset (Wreath G Q I))
    (hs : ∀ s ∈ S, projection G Q I s = 1) (ht : ∀ t ∈ T, projection G Q I t = 1) :
    ∃ Z : Finset (Wreath G Q I), (∀ z ∈ Z, projection G Q I z = 1) ∧
      ∀ (q : Q), ∀ s ∈ S, ∀ t ∈ T, shiftConjugate s t q ∈ Z := by
  classical
  let values (s t : Wreath G Q I) :=
    (inl : lamps G I →* Wreath G Q I) '' Set.range (lampConjugate (Q := Q) s.left t.left)
  have hz : (⋃ s ∈ (↑S : Set _), ⋃ t ∈ (↑T : Set _), values s t).Finite :=
    S.finite_toSet.biUnion fun s _ => T.finite_toSet.biUnion fun t _ =>
      (finite_lamp_conjugates Q s.left t.left).image _
  refine ⟨hz.toFinset,?_,?_⟩
  · intro z he
    obtain ⟨s,_,h⟩ := Set.mem_iUnion₂.mp (hz.mem_toFinset.mp he)
    obtain ⟨t,_,w,_,rfl⟩ := Set.mem_iUnion₂.mp h
    exact rightHom_inl w
  · intro q s he t he'
    rw [shiftConjugate_eq s t (hs s he) (ht t he')]
    exact hz.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨s,he,Set.mem_iUnion₂.mpr
      ⟨t,he',_,Set.mem_range_self q,rfl⟩⟩)

/-- No orbit assumption on I is needed in the conjugation condition. -/
theorem finiteConjugation_all (G Q I : Type) [Group G] [Group Q] [MulAction Q I] :
    FiniteConjugation (projection G Q I) (projection G Q I).ker := by
  intro S T hs ht
  obtain ⟨Z,hZ,h⟩ := all_shifts G Q I S T hs ht
  exact ⟨Z,hZ,fun _ a => ⟨1,fun i => inr (projection G Q I (a i)),
    fun i => ⟨(mul_one _).symm,h _⟩⟩⟩

end Paper8.Wreath
