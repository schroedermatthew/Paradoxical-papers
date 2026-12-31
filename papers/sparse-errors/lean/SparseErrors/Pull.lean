import SparseErrors.Borel

/-! # §5.2. Pull back an exhaustion by first return to a set -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open MulAction

def OnSet (G : Type) [Group G] [MulAction G X] (A : Set X) :=
  Hyperfinite (fun x y : A => y.val ∈ orbit G x.val)

variable [Countable G] [MeasurableConstSMul G X]
variable {Y : Type} [MeasurableSpace Y] [MeasurableEq Y]

/-- A measurable injection into the saturation of D. Stage n only joins
points whose first return index is at most n, to keep the fibers finite. -/
theorem OnSet.pull {D : Set X} (d : OnSet G D) (md : MeasurableSet D)
    (a : Y → X) (ma : Measurable a) (inj : Function.Injective a)
    (hit : ∀ y, ∃ g : G, g • a y ∈ D) :
    Hyperfinite (fun y z => a z ∈ orbit G (a y)) := by
  obtain ⟨e,onto⟩ := exists_surjective_nat G
  have ex (y) : ∃ i, e i • a y ∈ D := by
    obtain ⟨g,hg⟩ := hit y
    obtain ⟨i,rfl⟩ := onto g
    exact ⟨i,hg⟩
  let k (y) := Nat.find (ex y)
  have test (i) : MeasurableSet {y | e i • a y ∈ D} :=
    md.preimage ((measurable_const_smul _).comp ma)
  have mk : Measurable k := Measurable.find (f := fun i _ => i) (fun _ => measurable_const) test ex
  let v (y : Y) : D := ⟨e (k y) • a y,Nat.find_spec (ex y)⟩
  have mv : Measurable v :=
    (Measurable.find (f := fun i y => e i • a y)
      (fun _ => (measurable_const_smul _).comp ma) test ex).subtype_mk
  obtain ⟨J,t⟩ := d
  let K (n : ℕ) (y z : Y) := y = z ∨ k y ≤ n ∧ k z ≤ n ∧ J n (v y) (v z)
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro y z (eq|⟨a,b,h⟩)
      · exact .inl eq.symm
      exact .inr ⟨b,a,(t.eqv _).symm h⟩
    rintro y z w (rfl|⟨a,b,h⟩) q
    · exact q
    rcases q with rfl|⟨_,c,f⟩
    · exact .inr ⟨a,b,h⟩
    exact .inr ⟨a,c,(t.eqv n).trans h f⟩
  · intro n
    have b := (measurableSet_le mk (measurable_const (a := n))).mem
    exact ((measurable_fst.eq measurable_snd).or
      ((b.comp measurable_fst).and ((b.comp measurable_snd).and
        ((t.borel n).mem.comp ((mv.comp measurable_fst).prodMk
          (mv.comp measurable_snd)))))).setOf
  · intro n y
    let T (i : ℕ) := {p : D | J n (v y) p}.image (fun p => (e i)⁻¹ • p.val)
    have b : (⋃ i ∈ Set.Iic n, T i).Finite :=
      (Set.finite_Iic n).biUnion (fun i _ => (t.finite n _).image _)
    refine ((b.preimage inj.injOn).insert y).subset ?_
    rintro z (rfl|⟨_,kz,h⟩)
    · exact Set.mem_insert _ _
    exact .inr (Set.mem_iUnion₂.mpr ⟨_,kz,v z,h,inv_smul_smul _ _⟩)
  · rintro n m le y z (rfl|⟨b,c,h⟩)
    · exact .inl rfl
    exact .inr ⟨b.trans le,c.trans le,t.inc n m le _ _ h⟩
  intro y z
  have iff : (v z).val ∈ orbit G (v y).val ↔ a z ∈ orbit G (a y) := by
    rw [← orbit_eq_iff,← orbit_eq_iff]
    have eq (w) : orbit G (v w).val = orbit G (a w) := orbit_eq_iff.mpr ⟨_,rfl⟩
    rw [eq,eq]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (t.covers (v y) (v z)).mp (iff.mpr h)
    exact ⟨max i (max (k y) (k z)),.inr ⟨by omega,by omega,t.inc i _ (le_max_left _ _) _ _ hi⟩⟩
  rintro ⟨n,rfl|⟨_,_,h⟩⟩
  · exact ⟨1,one_smul _ _⟩
  exact iff.mp ((t.covers _ _).mpr ⟨n,h⟩)

end SparseErrors
