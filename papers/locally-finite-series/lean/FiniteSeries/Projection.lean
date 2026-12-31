import FiniteSeries.World
import FiniteSeries.Near

/-! # §6.1. Local finiteness of the kernel and the FC lamp factor -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)

abbrev Kernel := (proj χ).ker

def cut (n : ℕ) : Subgroup (group χ) :=
  ((window n).map (inl : Base →* World χ)).comap (group χ).subtype

theorem cut_finite (n) : (↑(cut χ n) : Set (group χ)).Finite := by
  exact Set.Finite.of_injOn (f := (group χ).subtype) (fun _ h => h)
    (group χ).subtype_injective.injOn ((window_finite n).image inl)

theorem cut_all (x) (h : x ∈ Kernel χ) : ∃ n, x ∈ cut χ n := by
  obtain ⟨n,m⟩ := bounded χ x
  change x.val.right = 1 at h
  exact ⟨n,Subgroup.mem_map.mpr ⟨_,m,SemidirectProduct.ext rfl h.symm⟩⟩

theorem locally_finite : LocallyFinite (proj χ) := by
  intro S f k
  let := f.fintype
  choose n hn using fun x : S => cut_all χ x (k x.property)
  let b := Finset.univ.sup n
  apply (cut_finite χ b).subset
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have le : n ⟨x,hx⟩ ≤ b := Finset.le_sup (Finset.mem_univ _)
  exact Subgroup.comap_mono (Subgroup.map_mono (window_mono le)) (hn ⟨x,hx⟩)

/-- Forget the quotient coordinate on the kernel. -/
def config : Kernel χ →* Base where
  toFun x := x.val.val.left
  map_one' := rfl
  map_mul' a b := by
    have e : a.val.val.right = 1 := a.property
    change (a.val.val*b.val.val).left = a.val.val.left*b.val.val.left
    rw [mul_left,e,map_one]
    rfl

def lamps : Kernel χ →* (ℤ → Lamp) := (MonoidHom.snd _ _).comp (config χ)

/-- Reflection subgroup inside the generated group. -/
def reflections : Subgroup (group χ) := (lamps χ).ker.map (Kernel χ).subtype

theorem le_kernel : reflections χ ≤ Kernel χ := Subgroup.map_subtype_le _

theorem refl_iff (x : group χ) :
    x ∈ reflections χ ↔ x.val.right = 1 ∧ x.val.left.2 = 1 := by
  constructor
  · rintro ⟨a,m,rfl⟩
    exact ⟨a.property,m⟩
  exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩

instance : (reflections χ).Normal where
  conj_mem x hx g := by
    obtain ⟨a,m⟩ := (refl_iff χ _).mp hx
    apply (refl_iff χ _).mpr
    constructor
    · exact (show g*x*g⁻¹ ∈ Kernel χ from Subgroup.Normal.conj_mem _ (le_kernel χ hx) g)
    change ((g.val*x.val*g.val⁻¹).left).2 = 1
    rw [mul_left,mul_left,mul_right,a,mul_one,inv_left,
      ← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
    simp [action,shift,m]
    rfl

theorem fc : Paint.FC (reflections χ) (Kernel χ) := by
  apply lamps_fc _ _ (lamps χ)
  · ext x
    rw [Subgroup.mem_subgroupOf,refl_iff]
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  intro x
  obtain ⟨n,h⟩ := bounded χ x.val
  exact ⟨rangeI n,lamp_support h⟩

end FiniteSeries.Model
