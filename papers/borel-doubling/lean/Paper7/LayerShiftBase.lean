import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.Separation.CompletelyRegular
import Paper7.FreeColors
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn

/-! # Paper 7, §14.4. The free shift and countable binary labels -/

noncomputable section
open Set Function Topology Classical
namespace Paper7.Layer

abbrev Cantor := ℕ → Bool

variable {G : Type} [Group G]

def shift (g : G) (z : G → Cantor) : G → Cantor := fun h => z (g⁻¹ * h)

def free (G : Type) [Group G] : Set (G → Cantor) :=
  {z | ∀ g : G, g ≠ 1 → shift g z ≠ z}

theorem continuous_shift (g : G) : Continuous (shift g) :=
  continuous_pi fun h => continuous_apply (g⁻¹ * h)

@[simp] theorem shift_one (z : G → Cantor) : shift 1 z = z := by funext h₁; simp [shift]

theorem shift_mul (g h : G) (z : G → Cantor) :
    shift (g * h) z = shift g (shift h z) := by funext h₁; simp [shift,mul_assoc]

theorem shift_free (g : G) {z : G → Cantor} (hz : z ∈ free G) : shift g z ∈ free G := by
  intro a ha e
  apply hz (g⁻¹ * (a * g))
  · intro k
    exact ha (mul_right_cancel ((inv_mul_eq_one.mp k).symm.trans (one_mul g).symm))
  · rw [shift_mul,shift_mul,e,← shift_mul,inv_mul_cancel,shift_one]

instance : MulAction G (free G) where
  smul g z := ⟨shift g z.val,shift_free g z.property⟩
  one_smul z := Subtype.ext (shift_one z.val)
  mul_smul g h z := Subtype.ext (shift_mul g h z.val)

@[simp] theorem smul_val (g : G) (z : free G) : (g • z).val = shift g z.val := rfl

instance : ContinuousConstSMul G (free G) where
  continuous_const_smul g := ((continuous_shift g).comp continuous_subtypeVal).subtype_mk _

theorem free_smul (g : G) (hg : g ≠ 1) (z : free G) : g • z ≠ z :=
  fun e => z.property g hg (congrArg Subtype.val e)

instance : Nonempty (free G) := by
  let z : G → Cantor := fun g _ => decide (g = 1)
  refine ⟨⟨z,fun g hg e => ?_⟩⟩
  have h := congrFun (congrFun e g) 0
  simp [shift,z,hg] at h

theorem free_gδ (G : Type) [Group G] [Countable G] : IsGδ (free G) := by
  have eq : free G = ⋂ g : {a : G // a ≠ 1}, {z | shift g.val z ≠ z} := by
    ext z
    rw [mem_iInter]
    exact ⟨fun h g => h _ g.property,fun h g hg => h ⟨g,hg⟩⟩
  rw [eq]
  exact IsGδ.iInter fun g => (isOpen_ne_fun (continuous_shift g.val) continuous_id).isGδ

instance [Countable G] : PolishSpace (free G) := by
  let : PolishSpace (G → Cantor) := by constructor
  exact (free_gδ G).polishSpace

section Coding

variable {I : Type} [Countable I] [Nonempty I]

/-- Each bit receives its own coordinate in a single Cantor label. -/
def place (I : Type) [Countable I] : I → ℕ :=
  (Countable.exists_injective_nat I).choose

theorem place_inj (I : Type) [Countable I] : Injective (place I) :=
  (Countable.exists_injective_nat I).choose_spec

def encode (c : I → Bool) : Cantor := c ∘ invFun (place I)

@[simp] theorem encode_apply (c : I → Bool) (i : I) : encode c (place I i) = c i :=
  congrArg c (leftInverse_invFun (place_inj I) i)

theorem continuous_encode : Continuous (encode (I := I)) :=
  continuous_pi fun k => continuous_apply (invFun (place I) k)

theorem encode_injective : Injective (encode (I := I)) := by
  intro c d eq
  funext i
  simpa using congrFun eq (place I i)

end Coding

end Paper7.Layer
