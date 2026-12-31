import LampQueries.Action
import Mathlib.MeasureTheory.Measure.Real

/-! # §5. Read a finite family of priorities from disjoint coordinates -/
open LampSpeed.Phase Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace LampQueries.Fair

variable {I U : Type} {d : ℕ}

theorem projection {u : I → U} (inj : Function.Injective u) :
    MeasurePreserving (fun x i => x (u i)) (coins U) (coins I) :=
  ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj inj⟩

theorem pullback [Fintype I] {u : I → U} (inj : Function.Injective u) (P : (I → Bool) → Prop) :
    (coins U).real {x | P (fun i => x (u i))} = (coins I).real {x | P x} := by
  have m : MeasurableSet {x | P x} := (Set.toFinite _).measurableSet
  exact congrArg ENNReal.toReal ((projection inj).measure_preimage m.nullMeasurableSet)

theorem pattern [Fintype I] (x : I → Bool) :
    (coins I).real {x} = 1/(2:ℝ)^Fintype.card I := by
  rw [measureReal_def,coins,Measure.infinitePi_eq_pi,Measure.pi_singleton]
  simp only [uniformOn_univ,Measure.count_singleton,Fintype.card_bool]
  simp

def value {d : ℕ} (bits : Fin d → Bool) : ℕ := (Fintype.equivFin _ bits).val

theorem value_injective : Function.Injective (value (d := d)) :=
  fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)

def key (addr : I × Fin d → W) (x : X) (i : I) := value fun k => x (addr (i,k))

variable {addr : I × Fin d → W}

theorem equal_key_exact (inj : Function.Injective addr) {i j : I} (ne : i ≠ j) :
    ν.real {x | key addr x i = key addr x j} = 1/(2:ℝ)^d := by
  let select := fun z : Bool × Fin d => addr (if z.1 then j else i,z.2)
  have embed : Function.Injective select := by
    rintro ⟨b,k⟩ ⟨c,l⟩ e
    have eq := inj e
    cases b <;> cases c <;> simp_all [Ne.symm ne]
  let diag : (Fin d → Bool) → Set (Bool × Fin d → Bool) := fun v => {(fun z : Bool × Fin d => v z.2)}
  let E := fun y => ∃ v : Fin d → Bool, y = fun z : Bool × Fin d => v z.2
  have sub : {x | key addr x i = key addr x j} ⊆ {x | E (fun z => x (select z))} := by
    intro x e
    have h := value_injective e
    refine ⟨fun k => x (addr (i,k)),?_⟩
    funext z
    rcases z with ⟨b,k⟩
    cases b
    · rfl
    exact (congrFun h k).symm
  have rev : {x | E (fun z => x (select z))} ⊆ {x | key addr x i = key addr x j} := by
    rintro x ⟨v,e⟩
    apply congrArg value
    funext k
    exact (congrFun e (false,k)).trans (congrFun e (true,k)).symm
  rw [Set.Subset.antisymm sub rev,pullback embed E]
  have eq : {x | E x} = ⋃ v, diag v := by ext; simp [diag,E,eq_comm]
  have dis : Pairwise (fun u v => Disjoint (diag u) (diag v)) := by
    intro u v ne
    apply Set.disjoint_left.mpr
    rintro x (a : x = _) (b : x = _)
    exact ne (funext fun k => congrFun (a.symm.trans b) (false,k))
  rw [eq,measureReal_iUnion_fintype (f := diag) dis (fun _ => (Set.toFinite _).measurableSet)]
  unfold diag
  simp_rw [pattern]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,two_mul,pow_add]
  push_cast
  field_simp

theorem equal_key (inj : Function.Injective addr) {i j : I} (ne : i ≠ j) :
    ν.real {x | key addr x i = key addr x j} ≤ 1/(2:ℝ)^d :=
  (equal_key_exact inj ne).le

end LampQueries.Fair
