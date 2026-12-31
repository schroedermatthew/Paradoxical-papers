import Paper8.ExampleTowers
import Paper8.ExampleLift
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Instances.Discrete

/-! §§10–11. A compact first factor from orientations of the free tree.
At least one endpoint points along each edge. Start with all arrows
towards the identity and pass to a minimal closed subsystem. -/

noncomputable section
open FreeGroup Paper8.Plane
namespace Paper8.Ends

abbrev Letter := Fin 2 × Bool
def flip (l : Letter) : Letter := (l.1,!l.2)
def step (l : Letter) : Q := freeEquiv (mk [l])

theorem reverse (l : Letter) : step (flip l) = (step l)⁻¹ := by
  rw [step,step,← _root_.map_inv]
  rfl

theorem step_gen (i : Fin 2) : step (i,true) = gen i := by
  change FreeGroup.lift gen (of i) = gen i
  simp

def valid : Set (Q → Letter) :=
  {x | ∀ g l, x g = l ∨ x (g * step l) = flip l}

theorem closed_valid : IsClosed valid := by
  have h (g : Q) (l : Letter) :
      IsClosed {x : Q → Letter | x g = l ∨ x (g * step l) = flip l} :=
    (isClosed_eq (continuous_apply g) continuous_const).union
      (isClosed_eq (continuous_apply _) continuous_const)
  simpa only [valid,← Set.ofPred_forall] using isClosed_iInter fun g => isClosed_iInter (h g)

abbrev Raw := ↥valid
instance : CompactSpace Raw := isCompact_iff_compactSpace.mp closed_valid.isCompact

instance : Nonempty Raw := by
  let x (g : Q) := ((freeEquiv.symm g⁻¹).toWord[0]?).getD (0,true)
  refine ⟨⟨x,?_⟩⟩
  intro g l
  by_cases h : freeEquiv.symm g⁻¹ ∈ startsWith l
  · exact Or.inl (by unfold x; rw [show (freeEquiv.symm g⁻¹).toWord[0]? = some l from h]; rfl)
  have m := startsWith_mk_mul (w := flip l) (freeEquiv.symm g⁻¹) (by simpa [flip] using h)
  have he : freeEquiv.symm ((g * step l)⁻¹) = mk [flip l] * freeEquiv.symm g⁻¹ := by
    rw [mul_inv_rev,← reverse,_root_.map_mul,step, MulEquiv.symm_apply_apply]
  right
  unfold x
  rw [he,show (mk [flip l] * freeEquiv.symm g⁻¹).toWord[0]? = some (flip l) from m]
  rfl

instance : MulAction Q Raw where
  smul a x := ⟨fun g => x.val (a⁻¹ * g),fun g l => by
    simpa only [mul_assoc] using x.property (a⁻¹ * g) l⟩
  one_smul x := Subtype.ext (funext fun g => by
    change x.val ((1:Q)⁻¹ * g) = x.val g; simp)
  mul_smul a b x := Subtype.ext (funext fun g => by
    change x.val ((a*b)⁻¹ * g) = x.val (b⁻¹ * (a⁻¹ * g)); rw [mul_inv_rev,mul_assoc])

instance : ContinuousConstSMul Q Raw where
  continuous_const_smul a := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro g
    exact (continuous_apply (a⁻¹ * g)).comp (continuous_subtypeVal (p := fun x => x ∈ valid))

instance : MetricSpace Raw := by
  let : Countable Q := distinct.countable
  exact TopologicalSpace.metrizableSpaceMetric ↥valid

private theorem component :
    ∃ W : Set Raw, IsClosed W ∧ W.Nonempty ∧ (∀ g : Q, ∀ x ∈ W, g • x ∈ W) ∧
      ∀ x ∈ W, ∀ V : Set Raw, IsOpen V → (W ∩ V).Nonempty → ∃ g : Q, g • x ∈ V := by
  obtain ⟨W,hc,hn,hi,hm⟩ := minimal_closed (X := Raw) (⊤ : Subgroup Q)
  refine ⟨W,hc,hn,fun g => hi ⟨g,by simp⟩,?_⟩
  intro x hx V hv hn'
  obtain ⟨g,hg⟩ := hm x hx V hv hn'
  exact ⟨g.val,hg⟩

def W := component.choose
abbrev Space := ↥W
instance : Nonempty Space := component.choose_spec.2.1.to_subtype
instance : CompactSpace Space := isCompact_iff_compactSpace.mp component.choose_spec.1.isCompact
instance : MulAction Q Space where
  smul a x := ⟨a • x.val,component.choose_spec.2.2.1 a _ x.property⟩
  one_smul x := Subtype.ext (one_smul Q x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)

instance : ContinuousConstSMul Q Space where
  continuous_const_smul a := Continuous.subtype_mk
    ((continuous_const_smul a).comp continuous_subtypeVal) _

theorem minimal : MulAction.IsMinimal Q Space := by
  apply (minimal_iff_hits _ _).mpr
  intro x O ho hn
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨y,hy⟩ := hn
  exact component.choose_spec.2.2.2 x.val x.property V hv ⟨y.val,y.property,hy⟩

def dir (x : Space) (g : Q) : Letter := x.val.val g

theorem local_dir (g : Q) : IsLocallyConstant fun x => dir x g := by
  exact (IsLocallyConstant.iff_continuous _).mpr
    ((continuous_apply g).comp (continuous_subtypeVal.comp continuous_subtypeVal))

theorem edge (x : Space) (g : Q) (l : Letter) :
    dir x g = l ∨ dir x (g * step l) = flip l := x.val.property g l

theorem translate (a : Q) (x : Space) (g : Q) :
    dir (a • x) g = dir x (a⁻¹ * g) := rfl

end Paper8.Ends
