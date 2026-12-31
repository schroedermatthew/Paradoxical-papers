import FiniteSeries.Greedy
import FiniteSeries.Growth

/-! # §3.3. Partition by H-orbits of selected points -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls
variable {Q : Type} [Group Q] {D : Balls G} {π : G →* Q} {k : ℕ}
    (N : D.Net π k X)

/-- The first tested move into V gives a Borel choice, even for nonfree actions. -/
theorem Net.select [MeasurableConstSMul G X] :
    ∃ p : X → X, Measurable p ∧ (∀ x, D.Near k x (p x)) ∧ ∀ x, N.V (p x) := by
  let : Nonempty ↥(D.B k) := ⟨⟨1,D.one _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat ↥(D.B k)
  have ex (x : X) : ∃ i, N.V ((e i).val • x) := by
    obtain ⟨t,ht,h⟩ := N.hits x
    obtain ⟨i,hi⟩ := he ⟨t,ht⟩
    exact ⟨i,by rw [hi];exact h⟩
  refine ⟨fun x => (e (Nat.find (ex x))).val • x,?_,fun x => ⟨_,(e _).prop,rfl⟩,
    fun x => Nat.find_spec (ex x)⟩
  exact Measurable.find (p := fun i x => N.V ((e i).val • x))
    (fun i => measurable_const_smul (e i).val)
    (fun i => (N.meas.comp (measurable_const_smul (e i).val)).setOf) ex

variable {p : X → X} (hp : Measurable p)

/-- Label cells by the orbits of the selected points under the finite subgroup. -/
def Net.partition [MeasurableEq X] [MeasurableConstSMul G X] (N : D.Net π k X)
    (hp : Measurable p) : Part X where
  r x y := ∃ h : N.H, h.val • p x = p y
  iseqv := by
    refine ⟨fun x => ⟨1,one_smul G _⟩,?_,?_⟩
    · rintro x y ⟨h,e⟩
      exact ⟨h⁻¹,inv_smul_eq_iff.mpr e.symm⟩
    · rintro x y z ⟨h,e⟩ ⟨g,l⟩
      exact ⟨g*h,by change (g.val*h.val) • p x = _;rw [mul_smul,e,l]⟩
  test := by
    let : Finite N.H := N.fin.to_subtype
    exact Measurable.exists fun h : N.H =>
      ((measurable_const_smul h.val).comp (hp.comp measurable_fst)).eq (hp.comp measurable_snd)

theorem Net.bounded [MeasurableEq X] [MeasurableConstSMul G X] (N : D.Net π k X)
    (hp : Measurable p) (near : ∀ x, D.Near k x (p x)) :
    ∃ d, D.Bounded (N.partition hp) d := by
  let : Finite N.H := N.fin.to_subtype
  choose a ha using (fun g : N.H => N.inner _ g.prop)
  obtain ⟨n,hn⟩ := (finite_range a).bddAbove
  refine ⟨2*k+n,?_⟩
  rintro x y ⟨h,e⟩
  have nh : D.Near n (p x) (p y) := ⟨_,D.mono (hn (mem_range_self h)) (ha h),e⟩
  exact (((near x).trans nh).trans (near y).symm).mono (by omega)

end Balls
end FiniteSeries
