import FiniteSeries.Support
import Mathlib.GroupTheory.SemidirectProduct

/-! # §6.1. The shifted generators in the full configuration product -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement

def prime (d : ℕ) := (choose_prime d).choose

theorem high (d) : d^2 < Paint.logStar (prime d) := (choose_prime d).choose_spec.2.2

instance (d : ℕ) : NeZero (prime d) := ⟨(choose_prime d).choose_spec.1.ne_zero⟩

abbrev Row (d : ℕ) := DihedralGroup (prime d)
abbrev Base := (∀ d : ℕ, ℤ → Row d) × (ℤ → Lamp)

def A (i : ℤ) : Base := (fun d j => if 0 < d ∧ j = i then sr 0 else 1,1)
def B (i : ℤ) : Base := (fun d j => if 0 < d ∧ j = i+d then sr (-1) else 1,1)
def light (i : ℤ) : Lamp →* Base where
  toFun g := (1,fun j => if j = i then g else 1)
  map_one' := by ext <;> simp
  map_mul' g h := by
    apply Prod.ext
    · exact (one_mul _).symm
    funext j
    by_cases h : j = i <;> simp [h]

theorem light_inj (i : ℤ) : Function.Injective (light i) := by
  intro x y e
  have h := congrArg (fun z => z.2 i) e
  simpa [light] using h

def shift (z : ℤ) : MulAut Base where
  toFun x := (fun d j => x.1 d (j-z),fun j => x.2 (j-z))
  invFun x := (fun d j => x.1 d (j+z),fun j => x.2 (j+z))
  left_inv x := by simp
  right_inv x := by simp
  map_mul' _ _ := rfl

theorem shift_A (z i) : shift z (A i) = A (i+z) := by
  simp [A,shift,sub_eq_iff_eq_add]
  rfl

theorem shift_B (z i) : shift z (B i) = B (i+z) := by
  simp [B,shift,sub_eq_iff_eq_add,add_right_comm i z]
  rfl

theorem shift_light (z i g) : shift z (light i g) = light (i+z) g := by
  simp [light,shift,sub_eq_iff_eq_add]
  rfl

def rangeI (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)
def gen (n : ℕ) : Set Base :=
  (A '' ↑(rangeI n)) ∪ (B '' ↑(rangeI n)) ∪ ⋃ i ∈ (↑(rangeI n) : Set ℤ), Set.range (light i)

theorem gen_mem (n x) : x ∈ gen n ↔
    (∃ i ∈ rangeI n, A i = x) ∨ (∃ i ∈ rangeI n, B i = x) ∨
      ∃ i ∈ rangeI n, ∃ g, light i g = x := by
  simp only [gen,mem_union,mem_image,Finset.mem_coe,mem_iUnion,or_assoc,mem_range,exists_prop]

theorem gen_finite (n) : (gen n).Finite :=
  (((rangeI n).finite_toSet.image _).union ((rangeI n).finite_toSet.image _)).union
    ((rangeI n).finite_toSet.biUnion fun _ _ => Set.finite_range _)

def window (n) := Subgroup.closure (gen n)

theorem window_mono : Monotone window := by
  intro i j l
  have m : rangeI i ⊆ rangeI j := by
    intro x hx
    simp only [rangeI,Finset.mem_Icc] at *
    omega
  apply Subgroup.closure_mono
  intro x h
  rw [gen_mem] at h ⊢
  rcases h with ⟨a,e,p⟩|⟨a,e,p⟩|⟨a,e,p⟩
  · exact .inl ⟨_,m e,p⟩
  · exact .inr (.inl ⟨_,m e,p⟩)
  exact .inr (.inr ⟨_,m e,p⟩)

theorem shift_mem {x : Base} {n : ℕ} (h : x ∈ window n) (z : ℤ) :
    shift z x ∈ window (n+z.natAbs) := by
  have k (i) (hi : i ∈ rangeI n) : i+z ∈ rangeI (n+z.natAbs) := by
    simp only [rangeI,Finset.mem_Icc] at *
    omega
  induction h using Subgroup.closure_induction with
  | mem x e =>
    apply Subgroup.subset_closure
    rw [gen_mem] at e ⊢
    rcases e with ⟨i,m,rfl⟩|⟨i,m,rfl⟩|⟨i,m,g,rfl⟩
    · exact .inl ⟨_,k i m,(shift_A z i).symm⟩
    · exact .inr (.inl ⟨_,k i m,(shift_B z i).symm⟩)
    exact .inr (.inr ⟨_,k i m,g,(shift_light z i g).symm⟩)
  | one => simp
  | mul _ _ _ _ a b => rw [map_mul];exact (window _).mul_mem a b
  | inv _ _ a => rw [map_inv];exact (window _).inv_mem a

end FiniteSeries.Model
