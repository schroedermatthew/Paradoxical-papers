import FiniteDeadlines.MarkerNet
import FiniteDeadlines.TileBound

/-! # §3.3. Finitely many Borel patches with a common origin for every short step -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open LampDimension.Strip

def colors (m : ℕ) :=
  (Set.Finite.pi' (fun _ : Fin m => Set.finite_Icc (-4:ℤ) 4)).toFinset

variable {m : ℕ} {X : Type*} [MulAction (Grid m) X] [MeasurableSpace X]

def Chart (B : Balls (Grid m)) (l : ℕ) (U : Set X) :=
  MeasurableSet U ∧ ∃ f : U → X, Measurable f ∧
    (∀ x, ∃ g : Grid m, g • f x = x.val) ∧
    ∀ x y, B.close l x.val y.val → f x = f y

theorem patches [TopologicalSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    [ContinuousConstSMul (Grid m) X] (B : Balls (Grid m)) (l : ℕ) (free : Free (Grid m) X) :
    ∃ U : Vec m → Set X, (∀ i, Chart B l (U i)) ∧ ∀ x, ∃ i ∈ colors m, x ∈ U i := by
  obtain ⟨n,b⟩ := upper_box ((B.K l).finite_toSet.image Multiplicative.toAdd)
  let s := (n:ℤ)+1
  have sp : 0 < s := by unfold s;omega
  let small (g : Grid m) := ∀ j, |g.toAdd j| ≤ 4*s
  have fin : {g | small g}.Finite := by
    apply ((Set.Finite.pi' (fun _ : Fin m => Set.finite_Icc (-(4*s)) (4*s))).preimage
      Multiplicative.toAdd.injective.injOn).subset
    exact fun g hg j => abs_le.mp (hg j)
  let S := fin.toFinset
  have test (g : Grid m) : g ∈ S ↔ small g := fin.mem_toFinset
  have one : (1 : Grid m) ∈ S := (test _).mpr fun _ => by
    change |(0:ℤ)| ≤ 4*s
    rw [abs_zero];omega
  have inv (g) (hg : g ∈ S) : g⁻¹ ∈ S := (test _).mpr fun j => by
    change |-g.toAdd j| ≤ 4*s
    rw [abs_neg]
    exact (test g).mp hg j
  obtain ⟨D,md,ne,near,sep⟩ := markers free S one inv
  let tag (g : Grid m) (j : Fin m) := g.toAdd j / s
  let T (i : Vec m) := S.filter fun g => tag g = i
  let U (i : Vec m) := {x | ∃ g ∈ T i, g • x ∈ D}
  refine ⟨U,fun i => ?_,fun x => ?_⟩
  · have borel : MeasurableSet (U i) := (Measurable.exists fun g : Grid m =>
      measurable_const.and (md.mem.comp (measurable_const_smul g))).setOf
    obtain ⟨p,mp,hp⟩ := local_projection (T i) md ne
    refine ⟨borel,fun x => (p x.val).val,(mp.comp measurable_subtypeVal).subtypeVal,
      fun x => ?_,fun x y e => ?_⟩
    · obtain ⟨g,_,eg⟩ := hp x.val x.prop
      exact ⟨g⁻¹,by dsimp;rw [← eg,inv_smul_smul]⟩
    obtain ⟨a,ha,ea⟩ := hp x.val x.prop
    obtain ⟨c,hc,ec⟩ := hp y.val y.prop
    obtain ⟨g,hg,eg⟩ := e
    let z := c*g*a⁻¹
    have mem : z ∈ S := by
      apply (test _).mpr
      intro j
      have e : c.toAdd j / s = a.toAdd j / s :=
        congrFun ((mem_filter.mp hc).2.trans (mem_filter.mp ha).2.symm) j
      have b1 := interval sp (c.toAdd j)
      have b2 := interval sp (a.toAdd j)
      rw [e,add_mul] at b1
      rw [add_mul] at b2
      have bg := abs_lt.mp (b _ ⟨g,hg,rfl⟩ j)
      change |c.toAdd j + g.toAdd j + -a.toAdd j| ≤ 4*s
      rw [abs_le]
      unfold s at *
      omega
    have eq : z • (p x.val).val = (p y.val).val := by
      rw [← ea,← ec]
      unfold z
      rw [mul_smul,inv_smul_smul,mul_smul,eg]
    exact (sep _ (p x.val).prop _ mem (eq.symm ▸ (p y.val).prop)).symm.trans eq
  obtain ⟨g,hg,hx⟩ := near x
  refine ⟨tag g,?_,g,mem_filter.mpr ⟨hg,rfl⟩,hx⟩
  unfold colors
  rw [Set.Finite.mem_toFinset]
  intro j
  have lim := abs_le.mp ((test g).mp hg j)
  have v := interval sp (g.toAdd j)
  change -4 ≤ g.toAdd j / s ∧ g.toAdd j / s ≤ 4
  constructor
  · by_contra! h
    have e := mul_le_mul_of_nonneg_right (show g.toAdd j / s + 1 ≤ -4 by omega) sp.le
    rw [neg_mul] at e
    omega
  by_contra! h
  exact (mul_lt_mul_of_pos_right h sp).not_ge (v.1.trans lim.2)

end Lattice
end FiniteDeadlines
