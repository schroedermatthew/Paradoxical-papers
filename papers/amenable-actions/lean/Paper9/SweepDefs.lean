import Paper9.TowerPull
import Paper9.CutDefs
import Mathlib.MeasureTheory.Measure.Real

/-! §7.1. A partial partition. A boundary point is charged only on
the first joining step for its edge. The anchor label can be reused
at later steps, since extra identifications cost nothing. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

structure State (T : Finset G) (η : ℝ) (X : Type) [MetricSpace X] [MulAction G X]
    [MeasurableSpace X] where
  P : Set X
  D : Set X
  cl : IsClopen P
  cd : IsClopen D
  step : X → G
  lc : IsLocallyConstant step
  cost : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
    μ.real D ≤ η * μ.real P
  cross : ∀ t ∈ T, ∀ x, x ∈ P ∨ t • x ∈ P →
    x ∈ D ∨ t • x ∈ D ∨ (x ∈ P ∧ t • x ∈ P ∧ step x • x = step (t • x) • (t • x))

def start (T : Finset G) (η : ℝ) (X : Type) [MetricSpace X] [MulAction G X]
    [MeasurableSpace X] : State T η X :=
  ⟨∅,∅,isClopen_empty,isClopen_empty,fun _ => 1,.const _,by simp,by simp⟩

def linked (p : State T η X) (x y : X) := p.step x • x = p.step y • y

lemma tower [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]
    (p : State T η X) : GTower G (linked p) := by
  have eq : Equivalence (linked p) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  have loc (x y) (e : linked p x y) :
      ∃ g : G, g • x = y ∧ ∀ᶠ z in 𝓝 x, linked p z (g • z) := by
    let g := (p.step y)⁻¹ * p.step x
    have a : g • x = y := by rw [show g = _ from rfl,mul_smul,e,inv_smul_smul]
    have b : ∀ᶠ z in 𝓝 (g • x), p.step z = p.step y := by rw [a]; exact p.lc.eventually_eq _
    refine ⟨g,a,?_⟩
    filter_upwards [p.lc.eventually_eq x,(continuous_const_smul g).continuousAt.eventually b]
      with z u v
    unfold linked
    rw [u,v,show g = _ from rfl,mul_smul,smul_inv_smul]
  have c := Cut.move p.lc
  refine ⟨⟨eq,isClosed_eq (c.comp continuous_fst) (c.comp continuous_snd),?_,?_⟩,
    fun x y => loc x y⟩
  · intro x y h
    obtain ⟨g,rfl,ev⟩ := loc x y h
    exact Absorb.local_move eq (Homeomorph.smul g) ev
  intro x
  refine ⟨_,(p.lc.isClopen_fiber (p.step x)).2,rfl,?_⟩
  intro a ha b hb h
  unfold linked at h
  rw [show p.step a = p.step x from ha,show p.step b = p.step x from hb] at h
  exact MulAction.injective _ h

def live (S : Finset G) (P : Set X) (x : X) := S.filter fun g => g • x ∉ P

omit [MetricSpace X] [MeasurableSpace X] in
lemma less {P Q : Set X} (le : P ⊆ Q) (S : Finset G) (x : X) :
    (live S Q x).card ≤ (live S P x).card :=
  Finset.card_le_card fun g h => by
    obtain ⟨m,n⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨m,fun e => n (le e)⟩

def Thin (η : ℝ) (S D : Finset G) (P : Set X) (x : X) :=
  η * (live S P x).card ≤ (D.card : ℝ)

def Shape (T S D : Finset G) (x : X) :=
  InjOn (fun g : G => g • x) S ∧
    ∀ g ∈ S, g ∉ D → ∀ t ∈ T, ∃ h ∈ S, (t*g) • x = h • x

end Paper9.Tower.Sweep
