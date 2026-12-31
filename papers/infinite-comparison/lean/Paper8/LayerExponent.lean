import Mathlib.GroupTheory.QuotientGroup.Basic
import Paper8.AbelianMultiples
import Paper8.LayerDirection

/-! §6.3. Pass to the quotient by the m-th powers of the layer.
The underlying compact space and its action are left unchanged. -/

open Finset
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8.Layer
variable {G R Q X : Type} [Group G] [Group R] [Group Q] [MulAction G X]
    (A : Subgroup R) [hN : A.Normal] [IsMulCommutative A]

def multiples (m : ℕ) : Subgroup R where
  carrier := {y | ∃ a ∈ A, a^m = y}
  one_mem' := ⟨1,A.one_mem,one_pow _⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    have h : Commute a b := congrArg Subtype.val (mul_comm (⟨a,ha⟩ : A) ⟨b,hb⟩)
    exact ⟨_,A.mul_mem ha hb,h.mul_pow m⟩
  inv_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,A.inv_mem ha,inv_pow a m⟩

instance multiples_normal (m : ℕ) : (multiples A m).Normal where
  conj_mem := by
    rintro _ ⟨a,ha,rfl⟩ g
    exact ⟨_,hN.conj_mem _ ha g,(map_pow (MulAut.conj g) a m).symm⟩

omit hN in
lemma multiples_le (m : ℕ) : multiples A m ≤ A := by
  rintro _ ⟨a,ha,rfl⟩
  exact A.pow_mem ha m

abbrev modMap (m : ℕ) := QuotientGroup.mk' (multiples A m)

lemma mod_one {m : ℕ} {a : R} (ha : a ∈ A) : modMap A m (a^m) = 1 := by
  change a^m ∈ (modMap A m).ker
  rw [modMap,QuotientGroup.ker_mk']
  exact ⟨_,ha,rfl⟩

lemma mod_orbit (ρ : G →* R) (hρ : Function.Surjective ρ)
    {b m : ℕ} (base : OrbitSize ρ.ker X b)
    (fix : ∀ a ∈ A.comap ρ, ∀ x : X, a^m • x = x) :
    OrbitSize ((modMap A m).comp ρ).ker X b := by
  intro x
  obtain ⟨E,he,hc⟩ := base x
  refine ⟨E,he.trans ?_,hc⟩
  ext y
  rw [MulAction.mem_orbit_iff,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g.val,show modMap A m (ρ g.val) = 1 by rw [show ρ g.val = 1 from g.property,map_one]⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    have hg : ρ g.val ∈ (modMap A m).ker := g.property
    have eqker : (modMap A m).ker = multiples A m := QuotientGroup.ker_mk' _
    rw [eqker] at hg
    obtain ⟨a,ha,eq⟩ := hg
    obtain ⟨w,rfl⟩ := hρ a
    refine ⟨⟨g.val * (w^m)⁻¹,?_⟩,?_⟩
    · rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,eq,mul_inv_cancel]
    · change (g.val * (w^m)⁻¹) • x = g.val • x
      rw [mul_smul,inv_smul_eq_iff.mpr (fix w ha x).symm]

lemma mod_finite (S : Finset R)
    (ht : ∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set R) => g.val * x * g.val⁻¹).Finite)
    (op : FiniteOperatorSpan A S) {m : ℕ} (hm : 0 < m) :
    let σ := modMap A m
    ∀ x ∈ A.map σ, (Set.range fun g : Subgroup.closure (↑(S.image σ) : Set _) =>
      g.val * x * g.val⁻¹).Finite := by
  intro σ x hx
  obtain ⟨c,hc,rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨T,_,good⟩ := orbit_mod_multiples A S ht op hm c hc
  apply (T.image σ).finite_toSet.subset
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  change g * σ c * g⁻¹ ∈ T.image σ
  rw [coe_image,← MonoidHom.map_closure] at hg
  obtain ⟨w,hw,he⟩ := Subgroup.mem_map.mp hg
  obtain ⟨t,ht',a,ha,eq⟩ := good w hw
  rw [← he,← map_inv,← map_mul,← map_mul,eq,map_mul,show σ (a^m) = 1 from mod_one A ha,mul_one]
  exact mem_image_of_mem _ ht'

end Paper8.Layer
