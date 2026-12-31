import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Basic

/-! # Paper 7, §2.3. The Stone extension as a closure of names

Store the point together with its truth values on translates of the
chosen sets. At a limit the point is determined by the truth values
on the open basis. The extra coordinate makes the projection continuous.
-/

noncomputable section
open Set Function TopologicalSpace Topology Classical
namespace Paper7.Stone
variable (G : Type) [Group G] {K I : Type} [TopologicalSpace K] [MulAction G K] (s : I → Set K)

def graph (x : K) : K × (I × G → Bool) :=
  (x,fun a => decide (a.2⁻¹ • x ∈ s a.1))

abbrev Model := ↥(closure (range (graph G s)))

def eval (x : K) : Model G s := ⟨graph G s x,subset_closure (mem_range_self x)⟩
def proj (y : Model G s) : K := y.val.1
def bits (y : Model G s) : I × G → Bool := y.val.2

instance [Nonempty K] : Nonempty (Model G s) := ⟨eval G s (Classical.arbitrary K)⟩
instance [CompactSpace K] : CompactSpace (Model G s) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem eval_inj : Injective (eval G s) := fun _ _ h => congrArg (proj G s) h

theorem dense : DenseRange (eval G s) := by
  intro x
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  exact x.property

theorem continuous_proj : Continuous (proj G s) := continuous_subtypeVal.fst
theorem continuous_bits : Continuous (bits G s) := continuous_subtypeVal.snd

theorem bit (i : I) (x : K) : bits G s (eval G s x) (i,1) = true ↔ x ∈ s i := by
  simp [bits,eval,graph]

theorem hat (i : I) :
    ∃ U : Set (Model G s), IsClopen U ∧ eval G s ⁻¹' U = s i := by
  let f := fun y => bits G s y (i,1)
  have cf : Continuous f := (continuous_apply _).comp (continuous_bits G s)
  exact ⟨f ⁻¹' {true},(isClopen_discrete _).preimage cf,Set.ext (bit G s i)⟩

variable {G}
def shift (g : G) (x : K × (I × G → Bool)) : K × (I × G → Bool) :=
  (g • x.1, fun a => x.2 (a.1,g⁻¹*a.2))

omit [TopologicalSpace K] in
theorem shift_graph (g : G) (x : K) : shift g (graph G s x) = graph G s (g • x) := by
  simp [shift,graph,mul_smul]

variable [ContinuousConstSMul G K]

theorem continuous_shift (g : G) : Continuous (shift (K := K) (I := I) g) :=
  ((continuous_const_smul g).comp continuous_fst).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

variable (G)
instance : MulAction G (Model G s) where
  smul g x := ⟨shift g x.val,(show MapsTo (shift g) (range (graph G s))
      (range (graph G s)) from by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,(shift_graph s g y).symm⟩).closure (continuous_shift g) x.property⟩
  one_smul x := Subtype.ext (show shift (1 : G) x.val = x.val by simp [shift])
  mul_smul g h x := Subtype.ext (show shift (g*h) x.val = shift g (shift h x.val) by
    simp [shift,mul_smul,mul_assoc])

instance : ContinuousConstSMul G (Model G s) where
  continuous_const_smul g := ((continuous_shift g).comp continuous_subtypeVal).subtype_mk _

theorem proj_smul (g : G) (y : Model G s) : proj G s (g • y) = g • proj G s y := rfl

theorem eval_smul (g : G) (x : K) : eval G s (g • x) = g • eval G s x :=
  Subtype.ext (shift_graph s g x).symm

end Paper7.Stone
